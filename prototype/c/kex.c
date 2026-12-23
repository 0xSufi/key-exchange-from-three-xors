/* Key exchange from three XORs and an AND gate: a prototype in C.
 *
 * NOT SECURE. The parameters are toys and the hidden outputs can be found in seconds (see ../README.md).
 *
 *   kex server PORT [--once]         listens on 127.0.0.1
 *   kex client HOST PORT MESSAGE
 *   kex selftest
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <netdb.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>

/* ---- Parameters (version "3XK1") ---- */

enum {
  N = 128,                 /* bits of the secret string x */
  M = 892,                 /* outputs: N^1.4, rounded up */
  T_BYTES = 64,            /* 512 encryptions of the same bit, one per bit of a 64-byte row */
  THRESHOLD = 320,         /* of 512 parities, at least this many zeros decrypt to 0 */
  KEY_BITS = 128,          /* runs of the one-bit exchange */
  KEY_BYTES = KEY_BITS / 8,
  PK_BYTES = M * 5,        /* five positions below N for each output */
  CT_BYTES = M * T_BYTES,  /* the ciphertext of one key bit */
  HASH = 32,
  TAG = 16,
  MAX_RECORD = 1 << 16
};
static const uint8_t MAGIC[4] = {'3', 'X', 'K', '1'};

static void die(const char *what) {
  fprintf(stderr, "error: %s\n", what);
  exit(1);
}

/* ---- Randomness ---- */

static void rand_bytes(void *buf, size_t n) {
  if (RAND_bytes(buf, (int)n) != 1) die("no randomness");
}

/* A uniform number below k, for k <= 65536. */
static uint32_t rand_below(uint32_t k) {
  uint32_t limit = 65536 - 65536 % k, v;
  uint8_t b[2];
  do {
    rand_bytes(b, 2);
    v = b[0] | (uint32_t)b[1] << 8;
  } while (v >= limit);
  return v % k;
}

static void rand_distinct(uint32_t k, uint32_t *out, int count) {
  for (int i = 0; i < count;) {
    out[i] = rand_below(k);
    int fresh = 1;
    for (int j = 0; j < i; j++) fresh &= out[j] != out[i];
    i += fresh;
  }
}

static void shuffle(uint8_t *a, int n) {
  for (int i = n - 1; i > 0; i--) {
    int j = (int)rand_below((uint32_t)i + 1);
    uint8_t t = a[i];
    a[i] = a[j];
    a[j] = t;
  }
}

/* ---- The encryption scheme ----
 *
 * Output i of Goldreich's function at the positions (a, b, c, d, e) = pk[5i .. 5i+4] is
 *     x[a] + x[b] + x[c] + x[d] x[e]  (mod 2).
 * The public key is a random list of positions in which four outputs are planted. Their XOR parts cancel, and their
 * AND parts add up to (x[p6] + x[p9]) (x[p7] + x[p8]), so the sum of the four outputs is 0 with probability 3/4.
 * The secret key is where the four outputs are. */

static void keygen(uint8_t pk[PK_BYTES], uint16_t sk[4]) {
  static const uint8_t plan[4][5] = {{0, 1, 2, 6, 7}, {0, 3, 4, 6, 8}, {1, 3, 5, 9, 7}, {2, 4, 5, 9, 8}};
  uint32_t p[10], s[4];
  rand_bytes(pk, PK_BYTES);
  for (int i = 0; i < PK_BYTES; i++) pk[i] &= N - 1;
  rand_distinct(N, p, 10);
  rand_distinct(M, s, 4);
  for (int r = 0; r < 4; r++) {
    uint8_t *row = pk + 5 * s[r];
    for (int c = 0; c < 5; c++) row[c] = (uint8_t)p[plan[r][c]];
    shuffle(row, 3);
    shuffle(row + 3, 2);
    sk[r] = (uint16_t)s[r];
  }
}

static int pk_is_valid(const uint8_t pk[PK_BYTES]) {
  uint8_t high = 0;
  for (int i = 0; i < PK_BYTES; i++) high |= pk[i];
  return high < N;
}

/* An encryption of 0 is 512 outputs of the function on fresh secrets, and an encryption of 1 is uniform.
 * Row i of the ciphertext holds output i of each of the 512. */
static void encrypt_bit(const uint8_t pk[PK_BYTES], int bit, uint8_t ct[CT_BYTES]) {
  if (bit) {
    rand_bytes(ct, CT_BYTES);
    return;
  }
  uint8_t x[N][T_BYTES];
  rand_bytes(x, sizeof x);
  for (int i = 0; i < M; i++) {
    const uint8_t *r = pk + 5 * i, *a = x[r[0]], *b = x[r[1]], *c = x[r[2]], *d = x[r[3]], *e = x[r[4]];
    uint8_t *out = ct + i * T_BYTES;
    for (int j = 0; j < T_BYTES; j++) out[j] = a[j] ^ b[j] ^ c[j] ^ (d[j] & e[j]);
  }
  OPENSSL_cleanse(x, sizeof x);
}

static int decrypt_bit(const uint16_t sk[4], const uint8_t ct[CT_BYTES]) {
  int ones = 0;
  for (int j = 0; j < T_BYTES; j++) {
    uint8_t z = 0;
    for (int r = 0; r < 4; r++) z ^= ct[sk[r] * T_BYTES + j];
    for (; z; z &= (uint8_t)(z - 1)) ones++;
  }
  return 8 * T_BYTES - ones >= THRESHOLD ? 0 : 1;
}

/* ---- Session keys and records ---- */

static void hmac(const uint8_t *key, size_t key_len, const uint8_t *msg, size_t msg_len, uint8_t out[HASH]) {
  unsigned int len = 0;
  if (!HMAC(EVP_sha256(), key, (int)key_len, msg, msg_len, out, &len) || len != HASH) die("HMAC failed");
}

/* HKDF-SHA256 (RFC 5869) with the transcript hash as salt, for one block of output. */
static void derive(const uint8_t raw[KEY_BYTES], const uint8_t th[HASH], const char *label, uint8_t out[HASH]) {
  uint8_t prk[HASH], info[64];
  size_t n = strlen(label);
  hmac(th, HASH, raw, KEY_BYTES, prk);
  memcpy(info, label, n);
  info[n] = 1;
  hmac(prk, HASH, info, n + 1, out);
  OPENSSL_cleanse(prk, sizeof prk);
}

typedef struct {
  uint8_t confirm[HASH], client[HASH], server[HASH];
} session_keys;

static void derive_all(const uint8_t raw[KEY_BYTES], const uint8_t th[HASH], session_keys *k) {
  derive(raw, th, "3xk1 confirm", k->confirm);
  derive(raw, th, "3xk1 client", k->client);
  derive(raw, th, "3xk1 server", k->server);
}

static void nonce_of(uint64_t seq, uint8_t nonce[12]) {
  memset(nonce, 0, 4);
  for (int i = 0; i < 8; i++) nonce[4 + i] = (uint8_t)(seq >> (8 * i));
}

/* A record is the length of the plaintext (4 bytes, little-endian), the ciphertext and a 16-byte tag, under
 * ChaCha20-Poly1305 with the length as associated data. out has room for 4 + len + 16 bytes. */
static int seal(const uint8_t key[HASH], uint64_t seq, const uint8_t *pt, uint32_t len, uint8_t *out) {
  uint8_t nonce[12];
  int n = 0, m = 0;
  nonce_of(seq, nonce);
  for (int i = 0; i < 4; i++) out[i] = (uint8_t)(len >> (8 * i));
  EVP_CIPHER_CTX *c = EVP_CIPHER_CTX_new();
  int ok = c && EVP_EncryptInit_ex(c, EVP_chacha20_poly1305(), NULL, NULL, NULL) &&
           EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_AEAD_SET_IVLEN, 12, NULL) && EVP_EncryptInit_ex(c, NULL, NULL, key, nonce) &&
           EVP_EncryptUpdate(c, NULL, &n, out, 4) && EVP_EncryptUpdate(c, out + 4, &n, pt, (int)len) &&
           EVP_EncryptFinal_ex(c, out + 4 + n, &m) && EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_AEAD_GET_TAG, TAG, out + 4 + len);
  EVP_CIPHER_CTX_free(c);
  return ok ? 0 : -1;
}

static int unseal(const uint8_t key[HASH], uint64_t seq, const uint8_t header[4], const uint8_t *body, uint32_t len,
                  uint8_t *pt) {
  uint8_t nonce[12], tag[TAG];
  int n = 0, m = 0;
  nonce_of(seq, nonce);
  memcpy(tag, body + len, TAG);
  EVP_CIPHER_CTX *c = EVP_CIPHER_CTX_new();
  int ok = c && EVP_DecryptInit_ex(c, EVP_chacha20_poly1305(), NULL, NULL, NULL) &&
           EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_AEAD_SET_IVLEN, 12, NULL) && EVP_DecryptInit_ex(c, NULL, NULL, key, nonce) &&
           EVP_DecryptUpdate(c, NULL, &n, header, 4) && EVP_DecryptUpdate(c, pt, &n, body, (int)len) &&
           EVP_CIPHER_CTX_ctrl(c, EVP_CTRL_AEAD_SET_TAG, TAG, tag) && EVP_DecryptFinal_ex(c, pt + n, &m) > 0;
  EVP_CIPHER_CTX_free(c);
  return ok ? 0 : -1;
}

/* ---- Sockets ---- */

static int read_all(int fd, void *buf, size_t n) {
  uint8_t *p = buf;
  while (n) {
    ssize_t r = recv(fd, p, n, 0);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return -1;
    p += r;
    n -= (size_t)r;
  }
  return 0;
}

static int write_all(int fd, const void *buf, size_t n) {
  const uint8_t *p = buf;
  while (n) {
    ssize_t r = send(fd, p, n, MSG_NOSIGNAL);
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return -1;
    p += r;
    n -= (size_t)r;
  }
  return 0;
}

static int send_record(int fd, const uint8_t key[HASH], uint64_t seq, const uint8_t *pt, uint32_t len) {
  uint8_t *buf = malloc(4 + (size_t)len + TAG);
  int ok = buf && seal(key, seq, pt, len, buf) == 0 && write_all(fd, buf, 4 + (size_t)len + TAG) == 0;
  free(buf);
  return ok ? 0 : -1;
}

/* Returns the plaintext, which the caller frees, or NULL. A zero byte follows it. */
static uint8_t *recv_record(int fd, const uint8_t key[HASH], uint64_t seq, uint32_t *len) {
  uint8_t header[4];
  if (read_all(fd, header, 4)) return NULL;
  *len = header[0] | (uint32_t)header[1] << 8 | (uint32_t)header[2] << 16 | (uint32_t)header[3] << 24;
  if (*len > MAX_RECORD) return NULL;
  uint8_t *body = malloc((size_t)*len + TAG), *pt = malloc((size_t)*len + 1);
  int ok = body && pt && read_all(fd, body, (size_t)*len + TAG) == 0 && unseal(key, seq, header, body, *len, pt) == 0;
  free(body);
  if (!ok) {
    free(pt);
    return NULL;
  }
  pt[*len] = 0;
  return pt;
}

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

#define CHECK(cond, what) \
  do { \
    if (!(cond)) { \
      fprintf(stderr, "error: %s\n", what); \
      goto done; \
    } \
  } while (0)

/* ---- Alice: the client ---- */

static int run_client(const char *host, const char *port, const char *message) {
  int fd = -1, status = 1;
  uint8_t *reply = NULL, *ct = malloc(CT_BYTES);
  EVP_MD_CTX *transcript = EVP_MD_CTX_new();
  uint8_t hello[4 + PK_BYTES], magic[4], raw[KEY_BYTES] = {0}, th[HASH], tag[HASH], expected[HASH];
  uint16_t sk[4];
  session_keys keys;
  uint32_t reply_len = 0;
  struct addrinfo hints = {.ai_socktype = SOCK_STREAM}, *addr = NULL;

  CHECK(ct && transcript && EVP_DigestInit_ex(transcript, EVP_sha256(), NULL), "out of memory");
  CHECK(strlen(message) <= MAX_RECORD, "message too long");
  CHECK(getaddrinfo(host, port, &hints, &addr) == 0, "cannot resolve host");
  for (struct addrinfo *a = addr; a && fd < 0; a = a->ai_next) {
    fd = socket(a->ai_family, a->ai_socktype, a->ai_protocol);
    if (fd >= 0 && connect(fd, a->ai_addr, a->ai_addrlen) != 0) {
      close(fd);
      fd = -1;
    }
  }
  CHECK(fd >= 0, "cannot connect");
  double start = now_ms();

  /* Message 1: the public key. */
  memcpy(hello, MAGIC, 4);
  keygen(hello + 4, sk);
  CHECK(write_all(fd, hello, sizeof hello) == 0, "send failed");
  EVP_DigestUpdate(transcript, hello, sizeof hello);

  /* Message 2: one ciphertext for each key bit. Alice's key is the decryption. */
  CHECK(read_all(fd, magic, 4) == 0 && memcmp(magic, MAGIC, 4) == 0, "not a 3XK1 server");
  EVP_DigestUpdate(transcript, magic, 4);
  for (int i = 0; i < KEY_BITS; i++) {
    CHECK(read_all(fd, ct, CT_BYTES) == 0, "connection lost");
    EVP_DigestUpdate(transcript, ct, CT_BYTES);
    raw[i >> 3] |= (uint8_t)(decrypt_bit(sk, ct) << (i & 7));
  }
  EVP_DigestFinal_ex(transcript, th, NULL);
  derive_all(raw, th, &keys);

  /* The server shows that it has the same key. */
  hmac(keys.confirm, HASH, th, HASH, expected);
  CHECK(read_all(fd, tag, HASH) == 0, "connection lost");
  CHECK(CRYPTO_memcmp(tag, expected, HASH) == 0, "the keys differ");
  fprintf(stderr, "client: key agreed in %.0f ms, %d bytes sent, %d received\n", now_ms() - start, 4 + PK_BYTES,
          4 + KEY_BITS * CT_BYTES + HASH);

  CHECK(send_record(fd, keys.client, 0, (const uint8_t *)message, (uint32_t)strlen(message)) == 0, "send failed");
  reply = recv_record(fd, keys.server, 0, &reply_len);
  CHECK(reply, "bad reply");
  fwrite(reply, 1, reply_len, stdout);
  putchar('\n');
  status = 0;
done:
  if (fd >= 0) close(fd);
  if (addr) freeaddrinfo(addr);
  EVP_MD_CTX_free(transcript);
  free(ct);
  free(reply);
  OPENSSL_cleanse(raw, sizeof raw);
  OPENSSL_cleanse(&keys, sizeof keys);
  OPENSSL_cleanse(sk, sizeof sk);
  return status;
}

/* ---- Bob: the server ---- */

static int serve_one(int fd) {
  int status = 1;
  uint8_t *message = NULL, *ct = malloc(CT_BYTES);
  EVP_MD_CTX *transcript = EVP_MD_CTX_new();
  uint8_t hello[4 + PK_BYTES], raw[KEY_BYTES], th[HASH], tag[HASH];
  session_keys keys;
  uint32_t len = 0;
  char reply[64];

  CHECK(ct && transcript && EVP_DigestInit_ex(transcript, EVP_sha256(), NULL), "out of memory");
  CHECK(read_all(fd, hello, sizeof hello) == 0, "connection lost");
  CHECK(memcmp(hello, MAGIC, 4) == 0 && pk_is_valid(hello + 4), "not a 3XK1 public key");
  EVP_DigestUpdate(transcript, hello, sizeof hello);

  /* Bob's key is 128 coin tosses. He encrypts each under Alice's public key. */
  rand_bytes(raw, sizeof raw);
  CHECK(write_all(fd, MAGIC, 4) == 0, "send failed");
  EVP_DigestUpdate(transcript, MAGIC, 4);
  for (int i = 0; i < KEY_BITS; i++) {
    encrypt_bit(hello + 4, raw[i >> 3] >> (i & 7) & 1, ct);
    EVP_DigestUpdate(transcript, ct, CT_BYTES);
    CHECK(write_all(fd, ct, CT_BYTES) == 0, "send failed");
  }
  EVP_DigestFinal_ex(transcript, th, NULL);
  derive_all(raw, th, &keys);
  hmac(keys.confirm, HASH, th, HASH, tag);
  CHECK(write_all(fd, tag, HASH) == 0, "send failed");

  message = recv_record(fd, keys.client, 0, &len);
  CHECK(message, "bad record: the keys differ, or the record was changed");
  for (uint32_t i = 0; i < len; i++)
    if (message[i] < 0x20 || message[i] == 0x7f) message[i] = '?';
  printf("message: %s\n", (const char *)message);
  fflush(stdout);
  snprintf(reply, sizeof reply, "received %u bytes", (unsigned)len);
  CHECK(send_record(fd, keys.server, 0, (const uint8_t *)reply, (uint32_t)strlen(reply)) == 0, "send failed");
  status = 0;
done:
  EVP_MD_CTX_free(transcript);
  free(ct);
  free(message);
  OPENSSL_cleanse(raw, sizeof raw);
  OPENSSL_cleanse(&keys, sizeof keys);
  return status;
}

static int run_server(const char *port, int once) {
  struct addrinfo hints = {.ai_family = AF_INET, .ai_socktype = SOCK_STREAM, .ai_flags = AI_NUMERICHOST}, *addr = NULL;
  int yes = 1, status = 0;
  if (getaddrinfo("127.0.0.1", port, &hints, &addr) != 0) die("bad port");
  int listener = socket(addr->ai_family, addr->ai_socktype, addr->ai_protocol);
  if (listener < 0) die("no socket");
  setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof yes);
  if (bind(listener, addr->ai_addr, addr->ai_addrlen) != 0 || listen(listener, 8) != 0) die("cannot listen");
  freeaddrinfo(addr);
  fprintf(stderr, "server: listening on 127.0.0.1:%s\n", port);
  do {
    int fd = accept(listener, NULL, NULL);
    if (fd < 0) {
      if (errno == EINTR) continue;
      die("accept failed");
    }
    struct timeval timeout = {.tv_sec = 10};
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout);
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout);
    status = serve_one(fd);
    close(fd);
  } while (!once);
  close(listener);
  return status;
}

/* ---- A run without a network ---- */

static int selftest(void) {
  uint8_t pk[PK_BYTES], raw[KEY_BYTES], *ct = malloc(CT_BYTES);
  uint16_t sk[4];
  int wrong = 0;
  if (!ct) die("out of memory");
  double start = now_ms();
  keygen(pk, sk);
  rand_bytes(raw, sizeof raw);
  for (int i = 0; i < KEY_BITS; i++) {
    int bit = raw[i >> 3] >> (i & 7) & 1;
    encrypt_bit(pk, bit, ct);
    wrong += decrypt_bit(sk, ct) != bit;
  }
  free(ct);
  printf("selftest: %d of %d key bits agree, %.0f ms\n", KEY_BITS - wrong, KEY_BITS, now_ms() - start);
  return wrong != 0;
}

int main(int argc, char **argv) {
  if (argc == 2 && strcmp(argv[1], "selftest") == 0) return selftest();
  if (argc >= 3 && strcmp(argv[1], "server") == 0)
    return run_server(argv[2], argc == 4 && strcmp(argv[3], "--once") == 0);
  if (argc == 5 && strcmp(argv[1], "client") == 0) return run_client(argv[2], argv[3], argv[4]);
  fprintf(stderr, "usage: %s server PORT [--once] | client HOST PORT MESSAGE | selftest\n", argv[0]);
  return 2;
}
