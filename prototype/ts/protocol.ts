// Key exchange from three XORs and an AND gate: what the client, the server and the eavesdropper share.
//
// NOT SECURE. The parameters are toys and the hidden outputs can be found in seconds (see ../README.md).
import { createCipheriv, createDecipheriv, createHmac, randomFillSync } from 'node:crypto';
import type { Socket } from 'node:net';

// ---- Parameters (version "3XK1") ----

export const N = 128; // bits of the secret string x
export const M = 892; // outputs: N^1.4, rounded up
export const T_BYTES = 64; // 512 encryptions of the same bit, one per bit of a 64-byte row
export const THRESHOLD = 320; // of 512 parities, at least this many zeros decrypt to 0
export const KEY_BITS = 128; // runs of the one-bit exchange
export const PK_BYTES = M * 5; // five positions below N for each output
export const CT_BYTES = M * T_BYTES; // the ciphertext of one key bit
export const HASH = 32;
export const TAG = 16;
export const MAX_RECORD = 1 << 16;
export const MAGIC = Buffer.from('3XK1', 'latin1');

export type SecretKey = [number, number, number, number];

// ---- Randomness ----

export function randomBytes(n: number): Buffer {
  return randomFillSync(Buffer.alloc(n));
}

/** A uniform number below k, for k <= 65536. */
function randomBelow(k: number): number {
  const limit = 65536 - (65536 % k);
  for (;;) {
    const v = randomBytes(2).readUInt16LE(0);
    if (v < limit) return v % k;
  }
}

function randomDistinct(k: number, count: number): number[] {
  const out: number[] = [];
  while (out.length < count) {
    const v = randomBelow(k);
    if (!out.includes(v)) out.push(v);
  }
  return out;
}

function shuffle(a: Uint8Array): void {
  for (let i = a.length - 1; i > 0; i--) {
    const j = randomBelow(i + 1);
    [a[i], a[j]] = [a[j], a[i]];
  }
}

// ---- The encryption scheme ----
//
// Output i of Goldreich's function at the positions (a, b, c, d, e) = pk[5i .. 5i+4] is
//     x[a] + x[b] + x[c] + x[d] x[e]  (mod 2).
// The public key is a random list of positions in which four outputs are planted. Their XOR parts cancel, and their
// AND parts add up to (x[p6] + x[p9]) (x[p7] + x[p8]), so the sum of the four outputs is 0 with probability 3/4.
// The secret key is where the four outputs are.

const PLAN = [
  [0, 1, 2, 6, 7],
  [0, 3, 4, 6, 8],
  [1, 3, 5, 9, 7],
  [2, 4, 5, 9, 8],
];

export function keygen(): { pk: Buffer; sk: SecretKey } {
  const pk = randomBytes(PK_BYTES);
  for (let i = 0; i < PK_BYTES; i++) pk[i] &= N - 1;
  const p = randomDistinct(N, 10);
  const s = randomDistinct(M, 4);
  PLAN.forEach((plan, r) => {
    const row = pk.subarray(5 * s[r], 5 * s[r] + 5);
    plan.forEach((index, c) => (row[c] = p[index]));
    shuffle(row.subarray(0, 3));
    shuffle(row.subarray(3, 5));
  });
  return { pk, sk: [s[0], s[1], s[2], s[3]] };
}

export function isPublicKey(pk: Uint8Array): boolean {
  return pk.length === PK_BYTES && pk.every((b) => b < N);
}

/** An encryption of 0 is 512 outputs of the function on fresh secrets, and an encryption of 1 is uniform.
 *  Row i of the ciphertext holds output i of each of the 512. */
export function encryptBit(pk: Uint8Array, bit: number): Buffer {
  if (bit) return randomBytes(CT_BYTES);
  const x = randomBytes(N * T_BYTES);
  const ct = Buffer.alloc(CT_BYTES);
  for (let i = 0; i < M; i++) {
    const a = pk[5 * i] * T_BYTES;
    const b = pk[5 * i + 1] * T_BYTES;
    const c = pk[5 * i + 2] * T_BYTES;
    const d = pk[5 * i + 3] * T_BYTES;
    const e = pk[5 * i + 4] * T_BYTES;
    const out = i * T_BYTES;
    for (let j = 0; j < T_BYTES; j++) ct[out + j] = x[a + j] ^ x[b + j] ^ x[c + j] ^ (x[d + j] & x[e + j]);
  }
  x.fill(0);
  return ct;
}

/** The number of zeros among the 512 sums of the outputs in `rows`. */
export function zeros(rows: readonly number[], ct: Uint8Array): number {
  let ones = 0;
  for (let j = 0; j < T_BYTES; j++) {
    let z = 0;
    for (const row of rows) z ^= ct[row * T_BYTES + j];
    for (; z; z &= z - 1) ones++;
  }
  return 8 * T_BYTES - ones;
}

export function decryptBit(sk: readonly number[], ct: Uint8Array): number {
  return zeros(sk, ct) >= THRESHOLD ? 0 : 1;
}

export function bitOf(raw: Uint8Array, i: number): number {
  return (raw[i >> 3] >> (i & 7)) & 1;
}

// ---- Session keys and records ----

export function hmac(key: Uint8Array, message: Uint8Array): Buffer {
  return createHmac('sha256', key).update(message).digest();
}

export interface SessionKeys {
  confirm: Buffer;
  client: Buffer;
  server: Buffer;
}

/** HKDF-SHA256 (RFC 5869) with the transcript hash as salt, for one block of output for each key. */
export function deriveKeys(raw: Uint8Array, th: Uint8Array): SessionKeys {
  const prk = hmac(th, raw);
  const expand = (label: string) => hmac(prk, Buffer.concat([Buffer.from(label, 'latin1'), Buffer.from([1])]));
  return { confirm: expand('3xk1 confirm'), client: expand('3xk1 client'), server: expand('3xk1 server') };
}

function nonceOf(seq: bigint): Buffer {
  const nonce = Buffer.alloc(12);
  nonce.writeBigUInt64LE(seq, 4);
  return nonce;
}

/** A record is the length of the plaintext (4 bytes, little-endian), the ciphertext and a 16-byte tag, under
 *  ChaCha20-Poly1305 with the length as associated data. */
export function seal(key: Uint8Array, seq: bigint, plaintext: Uint8Array): Buffer {
  const header = Buffer.alloc(4);
  header.writeUInt32LE(plaintext.length);
  const cipher = createCipheriv('chacha20-poly1305', key, nonceOf(seq), { authTagLength: TAG });
  cipher.setAAD(header, { plaintextLength: plaintext.length });
  return Buffer.concat([header, cipher.update(plaintext), cipher.final(), cipher.getAuthTag()]);
}

/** `body` is the ciphertext followed by the tag. Throws if the record does not verify. */
export function open(key: Uint8Array, seq: bigint, header: Uint8Array, body: Uint8Array): Buffer {
  const len = body.length - TAG;
  const decipher = createDecipheriv('chacha20-poly1305', key, nonceOf(seq), { authTagLength: TAG });
  decipher.setAAD(header, { plaintextLength: len });
  decipher.setAuthTag(body.subarray(len));
  try {
    return Buffer.concat([decipher.update(body.subarray(0, len)), decipher.final()]);
  } catch {
    throw new Error('bad record: the keys differ, or the record was changed');
  }
}

export function recordLength(header: Buffer): number {
  const len = header.readUInt32LE(0);
  if (len > MAX_RECORD) throw new Error('record too long');
  return len;
}

// ---- Sockets ----

/** Reads exact numbers of bytes from a socket, and writes with back-pressure. */
export class Connection {
  private readonly socket: Socket;
  private chunks: Buffer[] = [];
  private available = 0;
  private wake: (() => void) | null = null;
  private failure: Error | null = null;

  constructor(socket: Socket) {
    this.socket = socket;
    socket.on('data', (chunk: Buffer) => {
      this.chunks.push(chunk);
      this.available += chunk.length;
      this.wake?.();
    });
    const stop = (error: Error) => {
      this.failure ??= error;
      this.wake?.();
    };
    socket.on('end', () => stop(new Error('connection lost')));
    socket.on('error', stop);
    socket.on('timeout', () => stop(new Error('timed out')));
  }

  async read(n: number): Promise<Buffer> {
    while (this.available < n) {
      if (this.failure) throw this.failure;
      await new Promise<void>((resolve) => (this.wake = resolve));
      this.wake = null;
    }
    const out = Buffer.alloc(n);
    for (let filled = 0; filled < n; ) {
      const chunk = this.chunks[0];
      const take = Math.min(chunk.length, n - filled);
      chunk.copy(out, filled, 0, take);
      filled += take;
      if (take === chunk.length) this.chunks.shift();
      else this.chunks[0] = chunk.subarray(take);
    }
    this.available -= n;
    return out;
  }

  write(data: Uint8Array): Promise<void> {
    return new Promise((resolve, reject) => this.socket.write(data, (error) => (error ? reject(error) : resolve())));
  }

  async sendRecord(key: Uint8Array, seq: bigint, plaintext: Uint8Array): Promise<void> {
    if (plaintext.length > MAX_RECORD) throw new Error('message too long');
    await this.write(seal(key, seq, plaintext));
  }

  async receiveRecord(key: Uint8Array, seq: bigint): Promise<Buffer> {
    const header = await this.read(4);
    return open(key, seq, header, await this.read(recordLength(header) + TAG));
  }

  close(): void {
    this.socket.destroy();
  }
}
