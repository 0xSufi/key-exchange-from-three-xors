# Prototype of the key exchange, in C, C++ and TypeScript

A client and a server that have never met open a TCP connection, agree on a session key with the two-message
exchange of this repository, and then send each other an encrypted message. The three programs speak the same
protocol, so any client works with any server.

**This prototype is not secure, and it is not the scheme that the theorems are about.** An eavesdropper that reads
the session is included, and it takes less than a second.

## What is real here and what is not

The theorems say that a secure key exchange exists if Goldreich's function with three XORs and an AND gate is hard to
invert. The encryption scheme inside that exchange comes from note 000018 and has keys far too large to write down,
so nobody can run it.

The prototype keeps one half and replaces the other:

- **Kept: the exchange.** The message flow is the `exchange` of
  [`Definitions.lean`](../lean/ThreeXorsKeyExchange/Definitions.lean). Alice sends a public key. Bob tosses a coin,
  encrypts the outcome under that key, sends the ciphertext and keeps the coin as his key. Alice decrypts. The
  theorem `exchange_is_secure` holds for any encryption scheme and so for this one: the exchange is as good as the
  scheme.
- **Replaced: the encryption scheme.** The prototype uses a small scheme built on the same function with
  *n*<sup>1.4</sup> outputs, described below. It is there to make the exchange run. It is broken at every size at
  which it runs, and no claim is made for it at any size.
- **Added: everything around one bit.** The exchange agrees on one bit. The prototype runs it 128 times in parallel
  and derives session keys from the 128 bits, and the messages after that are protected by standard primitives. None
  of this is formalized.

## The scenario

A client with no shared secret sets up an encrypted session with a server, as in the key-exchange step of a TLS or
SSH connection, without the certificates.

    client                                                server
      |  -- "3XK1", public key (4460 bytes) ---------------> |
      |                                                      |  tosses 128 coins
      |  <-- "3XK1", 128 ciphertexts (57,088 bytes each), -- |
      |      confirmation (32 bytes)                         |
      |  decrypts 128 bits, checks the confirmation          |
      |  -- encrypted record: the message ------------------> |
      |  <-- encrypted record: "received N bytes" ----------- |

## Running it

    make -C c && make -C cpp
    c/kex server 4700                                  # or: cpp/kex server 4700, node ts/kex.ts server 4700
    cpp/kex client 127.0.0.1 4700 "door 3 opened"      # or: c/kex client ..., node ts/kex.ts client ...

    node ts/eve.ts 4701 4700                           # the eavesdropper: point the client at port 4701

    ./test.sh                                          # every client against every server, then the eavesdropper

It needs a C11 and a C++20 compiler, OpenSSL 3 with its headers, and Node 24 or later, which runs TypeScript files
directly. A server listens on 127.0.0.1 only and handles one session at a time.

| Language | Files | Symmetric primitives from |
|:-|:-|:-|
| C | [`c/kex.c`](c/kex.c) | OpenSSL |
| C++ | [`cpp/kex.cpp`](cpp/kex.cpp) | OpenSSL |
| TypeScript | [`ts/protocol.ts`](ts/protocol.ts), [`ts/kex.ts`](ts/kex.ts), [`ts/eve.ts`](ts/eve.ts) | `node:crypto` |

## The encryption scheme of the prototype

The secret string *x* has *n* = 128 bits and the function has *m* = 892 outputs, which is *n*<sup>1.4</sup> rounded
up. Output *i* has five positions (*a*, *b*, *c*, *d*, *e*) and is

> *x*<sub>a</sub> + *x*<sub>b</sub> + *x*<sub>c</sub> + *x*<sub>d</sub> *x*<sub>e</sub> (mod 2).

- **Public key.** The positions of all outputs, chosen at random, except for four outputs that are planted.
- **Secret key.** Which four outputs were planted. Their XOR parts use six positions, each in two of the four, so
  they cancel. Their AND parts are *x*<sub>d</sub>*x*<sub>e</sub>, *x*<sub>d</sub>*x*<sub>f</sub>,
  *x*<sub>g</sub>*x*<sub>e</sub> and *x*<sub>g</sub>*x*<sub>f</sub>, which add up to
  (*x*<sub>d</sub> + *x*<sub>g</sub>)(*x*<sub>e</sub> + *x*<sub>f</sub>). So the four outputs sum to 0 with
  probability 3/4.
- **Encryption of 0.** The outputs of the function on 512 fresh random strings *x*.
- **Encryption of 1.** 512 times *m* uniform bits.
- **Decryption.** Add the four planted outputs in each of the 512 blocks. The sum is 0 in about 384 blocks for an
  encryption of 0 and in about 256 for an encryption of 1. At least 320 zeros decrypt to 0.

A bit is decrypted wrongly with probability below 10<sup>-8</sup>, so the two parties disagree on some of the 128
bits about once in two million sessions. The client then sees a confirmation that does not fit, and stops.

Hiding a small set of outputs with a dependency in the public key is the idea of the schemes of Applebaum, Barak and
Wigderson (2010). Planting the AND parts so that they factor is a shortcut of this prototype, to keep ciphertexts
small. It has not been analysed by anyone.

## Why it is not secure

Whoever finds four outputs whose XOR parts cancel can decrypt. There are about *m*<sup>2</sup>/2 = 400,000 pairs of
outputs, and two pairs with the same sum give such a set. [`ts/eve.ts`](ts/eve.ts) does this. It relays a session
without changing a byte, then finds the planted outputs in the public key, recovers the 128 bits, checks them against
the server's confirmation and prints both messages:

    eve: found the hidden outputs 10, 228, 728, 840 in 195 ms, candidate 32
    eve: the client said: the code is 4471
    eve: the server said: received 16 bytes

Making *n* larger does not help, since the search stays polynomial in *m*. Hiding more than four outputs raises the
cost of the search, but I have not analysed that, and I know of no parameters of a scheme of this kind that both run
and resist attack. This is the gap that the theorems leave open: they show that security follows from the hardness of
the function, by a scheme that cannot be run.

Other limits:

- **Nothing is authenticated.** An attacker who can change messages can sit between the two parties. The theorems are
  about an eavesdropper who only listens, and so is the prototype.
- **Not reviewed and not hardened.** The code has had no review. It makes no claim about timing side channels.
- **One record each way.** A real protocol would also negotiate versions, limit sizes and handle errors in more
  detail.

## Wire format (version `3XK1`)

All numbers are little-endian.

| Message | Bytes | Contents |
|:-|:-|:-|
| Client hello | 4 + 4460 | `3XK1`, then five positions below 128 for each of the 892 outputs, one byte each |
| Server hello | 4 + 128 × 57,088 | `3XK1`, then one ciphertext for each key bit |
| Confirmation | 32 | HMAC-SHA256(confirmation key, transcript hash) |
| Record | 4 + *L* + 16 | *L*, then ChaCha20-Poly1305 of the plaintext with the four length bytes as associated data |

- **Ciphertext.** Row *i* has 64 bytes and holds output *i* of the 512 blocks. Block *j* is bit *j* mod 8 of byte
  *j* div 8.
- **Key bits.** Bit *i* of the key is bit *i* mod 8 of byte *i* div 8 of 16 bytes.
- **Transcript hash.** SHA-256 of the client hello followed by the server hello.
- **Session keys.** HKDF-SHA256 with the transcript hash as salt and the 16 key bytes as input. The labels
  `3xk1 confirm`, `3xk1 client` and `3xk1 server` give the confirmation key and one record key for each direction.
- **Nonce.** Four zero bytes, then the number of the record in its direction as 8 bytes, starting at 0.

## Last test run

`./test.sh` on Linux with gcc 12.4, OpenSSL 3.0.13 and Node 24.15:

- the self-test of each language agreed on 128 of 128 bits;
- all nine pairs of client and server agreed on a key and exchanged their messages;
- a server refused a public key with a position out of range;
- the eavesdropper read both messages of a session between a C++ client and a C server.

The TypeScript files pass the type check of TypeScript 5.9 with the options of
[`ts/tsconfig.json`](ts/tsconfig.json), which needs `@types/node`. Running them needs neither. A session on
one machine takes about 5 ms in C and C++ and 15 ms in TypeScript, and moves 7.3 MB, nearly all of it the 128
ciphertexts.
