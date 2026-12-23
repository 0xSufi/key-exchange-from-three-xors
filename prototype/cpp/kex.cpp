// Key exchange from three XORs and an AND gate: a prototype in C++20.
//
// NOT SECURE. The parameters are toys and the hidden outputs can be found in seconds (see ../README.md).
//
//   kex server PORT [--once]         listens on 127.0.0.1
//   kex client HOST PORT MESSAGE
//   kex selftest
#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <netdb.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>

namespace kex {

// ---- Parameters (version "3XK1") ----

constexpr std::size_t N = 128;                 // bits of the secret string x
constexpr std::size_t M = 892;                 // outputs: N^1.4, rounded up
constexpr std::size_t T_BYTES = 64;            // 512 encryptions of the same bit, one per bit of a 64-byte row
constexpr int THRESHOLD = 320;                 // of 512 parities, at least this many zeros decrypt to 0
constexpr std::size_t KEY_BITS = 128;          // runs of the one-bit exchange
constexpr std::size_t PK_BYTES = M * 5;        // five positions below N for each output
constexpr std::size_t CT_BYTES = M * T_BYTES;  // the ciphertext of one key bit
constexpr std::size_t TAG = 16;
constexpr std::uint32_t MAX_RECORD = 1 << 16;
constexpr std::array<std::uint8_t, 4> MAGIC = {'3', 'X', 'K', '1'};

using Bytes = std::vector<std::uint8_t>;
using View = std::span<const std::uint8_t>;
using Hash = std::array<std::uint8_t, 32>;
using RawKey = std::array<std::uint8_t, KEY_BITS / 8>;
using SecretKey = std::array<std::uint16_t, 4>;

struct Error : std::runtime_error {
  using std::runtime_error::runtime_error;
};

void require(bool condition, const char* what) {
  if (!condition) throw Error(what);
}

View view(std::string_view s) { return {reinterpret_cast<const std::uint8_t*>(s.data()), s.size()}; }

// ---- Randomness ----

void fill_random(std::span<std::uint8_t> out) {
  require(RAND_bytes(out.data(), static_cast<int>(out.size())) == 1, "no randomness");
}

// A uniform number below k, for k <= 65536.
std::uint32_t random_below(std::uint32_t k) {
  const std::uint32_t limit = 65536 - 65536 % k;
  for (;;) {
    std::array<std::uint8_t, 2> b;
    fill_random(b);
    const std::uint32_t v = b[0] | std::uint32_t{b[1]} << 8;
    if (v < limit) return v % k;
  }
}

template <std::size_t Count>
std::array<std::uint32_t, Count> random_distinct(std::uint32_t k) {
  std::array<std::uint32_t, Count> out{};
  for (std::size_t i = 0; i < Count;) {
    out[i] = random_below(k);
    if (std::find(out.begin(), out.begin() + i, out[i]) == out.begin() + i) ++i;
  }
  return out;
}

void shuffle(std::span<std::uint8_t> a) {
  for (std::size_t i = a.size(); i > 1; --i) std::swap(a[i - 1], a[random_below(static_cast<std::uint32_t>(i))]);
}

// ---- The encryption scheme ----
//
// Output i of Goldreich's function at the positions (a, b, c, d, e) = pk[5i .. 5i+4] is
//     x[a] + x[b] + x[c] + x[d] x[e]  (mod 2).
// The public key is a random list of positions in which four outputs are planted. Their XOR parts cancel, and their
// AND parts add up to (x[p6] + x[p9]) (x[p7] + x[p8]), so the sum of the four outputs is 0 with probability 3/4.
// The secret key is where the four outputs are.

struct KeyPair {
  Bytes pk;
  SecretKey sk;
};

KeyPair keygen() {
  static constexpr std::uint8_t plan[4][5] = {{0, 1, 2, 6, 7}, {0, 3, 4, 6, 8}, {1, 3, 5, 9, 7}, {2, 4, 5, 9, 8}};
  KeyPair keys{Bytes(PK_BYTES), {}};
  fill_random(keys.pk);
  for (auto& position : keys.pk) position &= N - 1;
  const auto p = random_distinct<10>(N);
  const auto s = random_distinct<4>(M);
  for (std::size_t r = 0; r < 4; ++r) {
    const auto row = std::span(keys.pk).subspan(5 * s[r], 5);
    for (std::size_t c = 0; c < 5; ++c) row[c] = static_cast<std::uint8_t>(p[plan[r][c]]);
    shuffle(row.first(3));
    shuffle(row.last(2));
    keys.sk[r] = static_cast<std::uint16_t>(s[r]);
  }
  return keys;
}

bool is_public_key(View pk) {
  return pk.size() == PK_BYTES && std::all_of(pk.begin(), pk.end(), [](std::uint8_t b) { return b < N; });
}

// An encryption of 0 is 512 outputs of the function on fresh secrets, and an encryption of 1 is uniform.
// Row i of the ciphertext holds output i of each of the 512.
void encrypt_bit(View pk, bool bit, std::span<std::uint8_t, CT_BYTES> ct) {
  if (bit) {
    fill_random(ct);
    return;
  }
  std::array<std::uint8_t, N * T_BYTES> x;
  fill_random(x);
  for (std::size_t i = 0; i < M; ++i) {
    const auto row = [&](std::size_t c) { return x.data() + pk[5 * i + c] * T_BYTES; };
    const std::uint8_t *a = row(0), *b = row(1), *c = row(2), *d = row(3), *e = row(4);
    std::uint8_t* out = ct.data() + i * T_BYTES;
    for (std::size_t j = 0; j < T_BYTES; ++j) out[j] = a[j] ^ b[j] ^ c[j] ^ (d[j] & e[j]);
  }
  OPENSSL_cleanse(x.data(), x.size());
}

bool decrypt_bit(const SecretKey& sk, std::span<const std::uint8_t, CT_BYTES> ct) {
  int ones = 0;
  for (std::size_t j = 0; j < T_BYTES; ++j) {
    std::uint8_t z = 0;
    for (const auto row : sk) z ^= ct[row * T_BYTES + j];
    ones += std::popcount(z);
  }
  return static_cast<int>(8 * T_BYTES) - ones < THRESHOLD;
}

bool bit_of(const RawKey& raw, std::size_t i) { return raw[i >> 3] >> (i & 7) & 1; }

// ---- Session keys and records ----

Hash hmac(View key, View message) {
  Hash out;
  unsigned int len = 0;
  require(HMAC(EVP_sha256(), key.data(), static_cast<int>(key.size()), message.data(), message.size(), out.data(),
               &len) != nullptr && len == out.size(), "HMAC failed");
  return out;
}

class Transcript {
 public:
  Transcript() : ctx_(EVP_MD_CTX_new()) {
    require(ctx_ && EVP_DigestInit_ex(ctx_.get(), EVP_sha256(), nullptr) == 1, "SHA-256 failed");
  }
  void add(View data) { require(EVP_DigestUpdate(ctx_.get(), data.data(), data.size()) == 1, "SHA-256 failed"); }
  Hash hash() {
    Hash out;
    require(EVP_DigestFinal_ex(ctx_.get(), out.data(), nullptr) == 1, "SHA-256 failed");
    return out;
  }

 private:
  struct Free {
    void operator()(EVP_MD_CTX* c) const { EVP_MD_CTX_free(c); }
  };
  std::unique_ptr<EVP_MD_CTX, Free> ctx_;
};

struct SessionKeys {
  Hash confirm, client, server;

  // HKDF-SHA256 (RFC 5869) with the transcript hash as salt, for one block of output for each key.
  SessionKeys(const RawKey& raw, const Hash& th) {
    Hash prk = hmac(th, raw);
    const auto expand = [&](std::string label) {
      label.push_back('\x01');
      return hmac(prk, view(label));
    };
    confirm = expand("3xk1 confirm");
    client = expand("3xk1 client");
    server = expand("3xk1 server");
    OPENSSL_cleanse(prk.data(), prk.size());
  }
  ~SessionKeys() { OPENSSL_cleanse(this, sizeof *this); }
  SessionKeys(const SessionKeys&) = delete;
  SessionKeys& operator=(const SessionKeys&) = delete;
};

// A record is the length of the plaintext (4 bytes, little-endian), the ciphertext and a 16-byte tag, under
// ChaCha20-Poly1305 with the length as associated data.
class Aead {
 public:
  Aead(const Hash& key, std::uint64_t seq, bool encrypt) : ctx_(EVP_CIPHER_CTX_new()), encrypt_(encrypt) {
    std::array<std::uint8_t, 12> nonce{};
    for (int i = 0; i < 8; ++i) nonce[4 + i] = static_cast<std::uint8_t>(seq >> (8 * i));
    require(ctx_ && EVP_CipherInit_ex(ctx_.get(), EVP_chacha20_poly1305(), nullptr, nullptr, nullptr, encrypt) == 1 &&
            EVP_CIPHER_CTX_ctrl(ctx_.get(), EVP_CTRL_AEAD_SET_IVLEN, 12, nullptr) == 1 &&
            EVP_CipherInit_ex(ctx_.get(), nullptr, nullptr, key.data(), nonce.data(), encrypt) == 1, "cipher failed");
  }

  Bytes seal(View plaintext) {
    Bytes out(4 + plaintext.size() + TAG);
    for (int i = 0; i < 4; ++i) out[i] = static_cast<std::uint8_t>(plaintext.size() >> (8 * i));
    int n = 0;
    require(encrypt_ && EVP_CipherUpdate(ctx_.get(), nullptr, &n, out.data(), 4) == 1 &&
            EVP_CipherUpdate(ctx_.get(), out.data() + 4, &n, plaintext.data(), static_cast<int>(plaintext.size())) == 1 &&
            EVP_CipherFinal_ex(ctx_.get(), out.data() + 4 + n, &n) == 1 &&
            EVP_CIPHER_CTX_ctrl(ctx_.get(), EVP_CTRL_AEAD_GET_TAG, TAG, out.data() + 4 + plaintext.size()) == 1,
            "cipher failed");
    return out;
  }

  // body is the ciphertext followed by the tag.
  Bytes open(View header, View body) {
    require(!encrypt_ && body.size() >= TAG, "bad record");
    const std::size_t len = body.size() - TAG;
    Bytes plaintext(len);
    std::array<std::uint8_t, TAG> tag;
    std::copy(body.begin() + static_cast<std::ptrdiff_t>(len), body.end(), tag.begin());
    int n = 0, m = 0;
    require(EVP_CipherUpdate(ctx_.get(), nullptr, &n, header.data(), static_cast<int>(header.size())) == 1 &&
            EVP_CipherUpdate(ctx_.get(), plaintext.data(), &n, body.data(), static_cast<int>(len)) == 1 &&
            EVP_CIPHER_CTX_ctrl(ctx_.get(), EVP_CTRL_AEAD_SET_TAG, TAG, tag.data()) == 1 &&
            EVP_CipherFinal_ex(ctx_.get(), plaintext.data() + n, &m) == 1,
            "bad record: the keys differ, or the record was changed");
    return plaintext;
  }

 private:
  struct Free {
    void operator()(EVP_CIPHER_CTX* c) const { EVP_CIPHER_CTX_free(c); }
  };
  std::unique_ptr<EVP_CIPHER_CTX, Free> ctx_;
  bool encrypt_;
};

// ---- Sockets ----

class Socket {
 public:
  explicit Socket(int fd) : fd_(fd) {}
  Socket(Socket&& other) noexcept : fd_(std::exchange(other.fd_, -1)) {}
  Socket(const Socket&) = delete;
  Socket& operator=(const Socket&) = delete;
  ~Socket() {
    if (fd_ >= 0) ::close(fd_);
  }
  int fd() const { return fd_; }

  void read(std::span<std::uint8_t> out) const {
    while (!out.empty()) {
      const ssize_t r = ::recv(fd_, out.data(), out.size(), 0);
      if (r < 0 && errno == EINTR) continue;
      require(r > 0, "connection lost");
      out = out.subspan(static_cast<std::size_t>(r));
    }
  }

  void write(View data) const {
    while (!data.empty()) {
      const ssize_t r = ::send(fd_, data.data(), data.size(), MSG_NOSIGNAL);
      if (r < 0 && errno == EINTR) continue;
      require(r > 0, "send failed");
      data = data.subspan(static_cast<std::size_t>(r));
    }
  }

  void send_record(const Hash& key, std::uint64_t seq, View plaintext) const {
    require(plaintext.size() <= MAX_RECORD, "message too long");
    write(Aead(key, seq, true).seal(plaintext));
  }

  Bytes receive_record(const Hash& key, std::uint64_t seq) const {
    std::array<std::uint8_t, 4> header;
    read(header);
    const std::uint32_t len = header[0] | std::uint32_t{header[1]} << 8 | std::uint32_t{header[2]} << 16 |
                              std::uint32_t{header[3]} << 24;
    require(len <= MAX_RECORD, "record too long");
    Bytes body(len + TAG);
    read(body);
    return Aead(key, seq, false).open(header, body);
  }

 private:
  int fd_;
};

struct AddrInfo {
  addrinfo* list = nullptr;
  AddrInfo(const char* host, const char* port, int flags) {
    addrinfo hints{};
    hints.ai_family = flags & AI_NUMERICHOST ? AF_INET : AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    hints.ai_flags = flags;
    require(::getaddrinfo(host, port, &hints, &list) == 0, "cannot resolve the address");
  }
  ~AddrInfo() { ::freeaddrinfo(list); }
  AddrInfo(const AddrInfo&) = delete;
  AddrInfo& operator=(const AddrInfo&) = delete;
};

Socket connect_to(const char* host, const char* port) {
  const AddrInfo addr(host, port, 0);
  for (const addrinfo* a = addr.list; a; a = a->ai_next) {
    Socket s(::socket(a->ai_family, a->ai_socktype, a->ai_protocol));
    if (s.fd() >= 0 && ::connect(s.fd(), a->ai_addr, a->ai_addrlen) == 0) return s;
  }
  throw Error("cannot connect");
}

// ---- Alice: the client ----

void run_client(const char* host, const char* port, std::string_view message) {
  require(message.size() <= MAX_RECORD, "message too long");
  const Socket socket = connect_to(host, port);
  const auto start = std::chrono::steady_clock::now();
  Transcript transcript;

  // Message 1: the public key.
  KeyPair keys = keygen();
  Bytes hello(MAGIC.begin(), MAGIC.end());
  hello.insert(hello.end(), keys.pk.begin(), keys.pk.end());
  socket.write(hello);
  transcript.add(hello);

  // Message 2: one ciphertext for each key bit. Alice's key is the decryption.
  std::array<std::uint8_t, 4> magic;
  socket.read(magic);
  require(magic == MAGIC, "not a 3XK1 server");
  transcript.add(magic);
  RawKey raw{};
  Bytes ct(CT_BYTES);
  const std::span<std::uint8_t, CT_BYTES> ciphertext(ct);
  for (std::size_t i = 0; i < KEY_BITS; ++i) {
    socket.read(ciphertext);
    transcript.add(ciphertext);
    raw[i >> 3] |= static_cast<std::uint8_t>(decrypt_bit(keys.sk, ciphertext) << (i & 7));
  }
  const Hash th = transcript.hash();
  const SessionKeys session(raw, th);
  OPENSSL_cleanse(raw.data(), raw.size());
  OPENSSL_cleanse(keys.sk.data(), sizeof keys.sk);

  // The server shows that it has the same key.
  Hash tag;
  socket.read(tag);
  const Hash expected = hmac(session.confirm, th);
  require(CRYPTO_memcmp(tag.data(), expected.data(), tag.size()) == 0, "the keys differ");
  const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - start);
  std::cerr << "client: key agreed in " << ms.count() << " ms, " << hello.size() << " bytes sent, "
            << 4 + KEY_BITS * CT_BYTES + tag.size() << " received\n";

  socket.send_record(session.client, 0, view(message));
  const Bytes reply = socket.receive_record(session.server, 0);
  std::cout << std::string(reply.begin(), reply.end()) << '\n';
}

// ---- Bob: the server ----

void serve_one(const Socket& socket) {
  Transcript transcript;
  Bytes hello(4 + PK_BYTES);
  socket.read(hello);
  const View pk = View(hello).subspan(4);
  require(std::equal(MAGIC.begin(), MAGIC.end(), hello.begin()) && is_public_key(pk), "not a 3XK1 public key");
  transcript.add(hello);

  // Bob's key is 128 coin tosses. He encrypts each under Alice's public key.
  RawKey raw;
  fill_random(raw);
  socket.write(MAGIC);
  transcript.add(MAGIC);
  Bytes ct(CT_BYTES);
  const std::span<std::uint8_t, CT_BYTES> ciphertext(ct);
  for (std::size_t i = 0; i < KEY_BITS; ++i) {
    encrypt_bit(pk, bit_of(raw, i), ciphertext);
    transcript.add(ciphertext);
    socket.write(ciphertext);
  }
  const Hash th = transcript.hash();
  const SessionKeys session(raw, th);
  OPENSSL_cleanse(raw.data(), raw.size());
  socket.write(hmac(session.confirm, th));

  Bytes message = socket.receive_record(session.client, 0);
  for (auto& byte : message)
    if (byte < 0x20 || byte == 0x7f) byte = '?';
  std::cout << "message: " << std::string(message.begin(), message.end()) << std::endl;
  socket.send_record(session.server, 0, view("received " + std::to_string(message.size()) + " bytes"));
}

int run_server(const char* port, bool once) {
  const AddrInfo addr("127.0.0.1", port, AI_NUMERICHOST);
  const Socket listener(::socket(addr.list->ai_family, addr.list->ai_socktype, addr.list->ai_protocol));
  const int yes = 1;
  ::setsockopt(listener.fd(), SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes);
  require(listener.fd() >= 0 && ::bind(listener.fd(), addr.list->ai_addr, addr.list->ai_addrlen) == 0 &&
          ::listen(listener.fd(), 8) == 0, "cannot listen");
  std::cerr << "server: listening on 127.0.0.1:" << port << '\n';
  int status = 0;
  do {
    const int fd = ::accept(listener.fd(), nullptr, nullptr);
    if (fd < 0 && errno == EINTR) continue;
    require(fd >= 0, "accept failed");
    const Socket socket(fd);
    const timeval timeout{10, 0};
    ::setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout);
    ::setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout);
    try {
      serve_one(socket);
      status = 0;
    } catch (const Error& e) {
      std::cerr << "error: " << e.what() << '\n';
      status = 1;
    }
  } while (!once);
  return status;
}

// ---- A run without a network ----

int selftest() {
  const auto start = std::chrono::steady_clock::now();
  const KeyPair keys = keygen();
  RawKey raw;
  fill_random(raw);
  Bytes ct(CT_BYTES);
  const std::span<std::uint8_t, CT_BYTES> ciphertext(ct);
  std::size_t wrong = 0;
  for (std::size_t i = 0; i < KEY_BITS; ++i) {
    encrypt_bit(keys.pk, bit_of(raw, i), ciphertext);
    wrong += decrypt_bit(keys.sk, ciphertext) != bit_of(raw, i);
  }
  const auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - start);
  std::cout << "selftest: " << KEY_BITS - wrong << " of " << KEY_BITS << " key bits agree, " << ms.count() << " ms\n";
  return wrong != 0;
}

}  // namespace kex

int main(int argc, char** argv) {
  const std::vector<std::string_view> args(argv + 1, argv + argc);
  try {
    if (args.size() == 1 && args[0] == "selftest") return kex::selftest();
    if (args.size() >= 2 && args[0] == "server")
      return kex::run_server(argv[2], args.size() == 3 && args[2] == "--once");
    if (args.size() == 4 && args[0] == "client") {
      kex::run_client(argv[2], argv[3], args[3]);
      return 0;
    }
  } catch (const kex::Error& e) {
    std::cerr << "error: " << e.what() << '\n';
    return 1;
  }
  std::cerr << "usage: " << argv[0] << " server PORT [--once] | client HOST PORT MESSAGE | selftest\n";
  return 2;
}
