// Key exchange from three XORs and an AND gate: a prototype in TypeScript, for Node 24 or later.
//
// NOT SECURE. The parameters are toys and the hidden outputs can be found in seconds (see ../README.md).
//
//   node kex.ts server PORT [--once]         listens on 127.0.0.1
//   node kex.ts client HOST PORT MESSAGE
//   node kex.ts selftest
import { createHash, timingSafeEqual } from 'node:crypto';
import { connect, createServer } from 'node:net';
import type { Socket } from 'node:net';
import {
  CT_BYTES, Connection, HASH, KEY_BITS, MAGIC, MAX_RECORD, PK_BYTES,
  bitOf, decryptBit, deriveKeys, encryptBit, hmac, isPublicKey, keygen, randomBytes,
} from './protocol.ts';

// ---- Alice: the client ----

async function runClient(host: string, port: number, message: string): Promise<void> {
  const text = Buffer.from(message, 'utf8');
  if (text.length > MAX_RECORD) throw new Error('message too long');
  const socket = await new Promise<Socket>((resolve, reject) => {
    const s = connect(port, host, () => resolve(s));
    s.once('error', () => reject(new Error('cannot connect')));
  });
  const connection = new Connection(socket);
  try {
    const start = performance.now();
    const transcript = createHash('sha256');

    // Message 1: the public key.
    const { pk, sk } = keygen();
    const hello = Buffer.concat([MAGIC, pk]);
    await connection.write(hello);
    transcript.update(hello);

    // Message 2: one ciphertext for each key bit. Alice's key is the decryption.
    const magic = await connection.read(4);
    if (!magic.equals(MAGIC)) throw new Error('not a 3XK1 server');
    transcript.update(magic);
    const raw = Buffer.alloc(KEY_BITS / 8);
    for (let i = 0; i < KEY_BITS; i++) {
      const ct = await connection.read(CT_BYTES);
      transcript.update(ct);
      raw[i >> 3] |= decryptBit(sk, ct) << (i & 7);
    }
    const th = transcript.digest();
    const keys = deriveKeys(raw, th);

    // The server shows that it has the same key.
    const tag = await connection.read(HASH);
    if (!timingSafeEqual(tag, hmac(keys.confirm, th))) throw new Error('the keys differ');
    const ms = Math.round(performance.now() - start);
    console.error(`client: key agreed in ${ms} ms, ${hello.length} bytes sent, ${4 + KEY_BITS * CT_BYTES + HASH} received`);

    await connection.sendRecord(keys.client, 0n, text);
    console.log((await connection.receiveRecord(keys.server, 0n)).toString('utf8'));
  } finally {
    connection.close();
  }
}

// ---- Bob: the server ----

async function serveOne(connection: Connection): Promise<void> {
  const transcript = createHash('sha256');
  const hello = await connection.read(4 + PK_BYTES);
  const pk = hello.subarray(4);
  if (!hello.subarray(0, 4).equals(MAGIC) || !isPublicKey(pk)) throw new Error('not a 3XK1 public key');
  transcript.update(hello);

  // Bob's key is 128 coin tosses. He encrypts each under Alice's public key.
  const raw = randomBytes(KEY_BITS / 8);
  await connection.write(MAGIC);
  transcript.update(MAGIC);
  for (let i = 0; i < KEY_BITS; i++) {
    const ct = encryptBit(pk, bitOf(raw, i));
    transcript.update(ct);
    await connection.write(ct);
  }
  const th = transcript.digest();
  const keys = deriveKeys(raw, th);
  await connection.write(hmac(keys.confirm, th));

  const message = await connection.receiveRecord(keys.client, 0n);
  const printable = Buffer.from(message.map((b) => (b < 0x20 || b === 0x7f ? 0x3f : b)));
  console.log(`message: ${printable.toString('utf8')}`);
  await connection.sendRecord(keys.server, 0n, Buffer.from(`received ${message.length} bytes`, 'latin1'));
}

function runServer(port: number, once: boolean): void {
  let busy = Promise.resolve();
  const server = createServer((socket) => {
    socket.setTimeout(10_000);
    const connection = new Connection(socket);
    // One session at a time, in the order in which the clients connect.
    busy = busy.then(async () => {
      try {
        await serveOne(connection);
      } catch (error) {
        console.error(`error: ${(error as Error).message}`);
        process.exitCode = 1;
      } finally {
        socket.end();
        if (once) server.close();
      }
    });
  });
  server.listen(port, '127.0.0.1', () => console.error(`server: listening on 127.0.0.1:${port}`));
}

// ---- A run without a network ----

function selftest(): number {
  const start = performance.now();
  const { pk, sk } = keygen();
  const raw = randomBytes(KEY_BITS / 8);
  let wrong = 0;
  for (let i = 0; i < KEY_BITS; i++) wrong += Number(decryptBit(sk, encryptBit(pk, bitOf(raw, i))) !== bitOf(raw, i));
  const ms = Math.round(performance.now() - start);
  console.log(`selftest: ${KEY_BITS - wrong} of ${KEY_BITS} key bits agree, ${ms} ms`);
  return wrong ? 1 : 0;
}

const args = process.argv.slice(2);
if (args.length === 1 && args[0] === 'selftest') {
  process.exitCode = selftest();
} else if (args.length >= 2 && args[0] === 'server') {
  runServer(Number(args[1]), args[2] === '--once');
} else if (args.length === 4 && args[0] === 'client') {
  runClient(args[1], Number(args[2]), args[3]).catch((error: Error) => {
    console.error(`error: ${error.message}`);
    process.exitCode = 1;
  });
} else {
  console.error('usage: node kex.ts server PORT [--once] | client HOST PORT MESSAGE | selftest');
  process.exitCode = 2;
}
