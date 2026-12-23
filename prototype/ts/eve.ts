// An eavesdropper on the prototype. It relays a session between a client and a server without changing a byte,
// and afterwards reads the session from what it saw.
//
// It finds the four hidden outputs in the public key by looking for four outputs whose XOR parts cancel, which takes
// about M^2 steps. This is why the prototype is not secure at any size at which it runs.
//
//   node eve.ts LISTEN_PORT SERVER_PORT [--once]         both on 127.0.0.1
import { createHash, timingSafeEqual } from 'node:crypto';
import { connect, createServer } from 'node:net';
import {
  CT_BYTES, HASH, KEY_BITS, M, PK_BYTES, TAG, THRESHOLD,
  deriveKeys, hmac, open, recordLength, zeros,
} from './protocol.ts';

/** All sets of four outputs whose XOR parts sum to zero: two pairs of outputs with the same sum. */
function* candidates(pk: Uint8Array): Generator<number[]> {
  const xorPart = Array.from({ length: M }, (_, i) =>
    (1n << BigInt(pk[5 * i])) ^ (1n << BigInt(pk[5 * i + 1])) ^ (1n << BigInt(pk[5 * i + 2])));
  const pairsBySum = new Map<bigint, number[][]>();
  for (let i = 0; i < M; i++) {
    for (let j = i + 1; j < M; j++) {
      const sum = xorPart[i] ^ xorPart[j];
      const pairs = pairsBySum.get(sum);
      if (!pairs) {
        pairsBySum.set(sum, [[i, j]]);
        continue;
      }
      for (const [k, l] of pairs) if (k !== i && k !== j && l !== i && l !== j) yield [k, l, i, j];
      pairs.push([i, j]);
    }
  }
}

function attack(fromClient: Buffer, fromServer: Buffer): void {
  const helloEnd = 4 + PK_BYTES;
  const ciphertextsEnd = 4 + KEY_BITS * CT_BYTES;
  if (fromClient.length < helloEnd || fromServer.length < ciphertextsEnd + HASH) {
    console.log('eve: the session was cut short');
    return;
  }
  const pk = fromClient.subarray(4, helloEnd);
  const tag = fromServer.subarray(ciphertextsEnd, ciphertextsEnd + HASH);
  const th = createHash('sha256').update(fromClient.subarray(0, helloEnd)).update(fromServer.subarray(0, ciphertextsEnd)).digest();

  const start = performance.now();
  let tried = 0;
  for (const rows of candidates(pk)) {
    tried++;
    // Decrypt as the client does, and see whether the server's confirmation fits the key.
    const raw = Buffer.alloc(KEY_BITS / 8);
    for (let i = 0; i < KEY_BITS; i++) {
      const ct = fromServer.subarray(4 + i * CT_BYTES, 4 + (i + 1) * CT_BYTES);
      if (zeros(rows, ct) < THRESHOLD) raw[i >> 3] |= 1 << (i & 7);
    }
    const keys = deriveKeys(raw, th);
    if (!timingSafeEqual(tag, hmac(keys.confirm, th))) continue;

    const ms = Math.round(performance.now() - start);
    console.log(`eve: found the hidden outputs ${[...rows].sort((a, b) => a - b).join(', ')} in ${ms} ms, candidate ${tried}`);
    const read = (who: string, key: Buffer, stream: Buffer) => {
      if (stream.length < 4 + TAG) return;
      const header = stream.subarray(0, 4);
      const body = stream.subarray(4, 4 + recordLength(header) + TAG);
      console.log(`eve: the ${who} said: ${open(key, 0n, header, body).toString('utf8')}`);
    };
    read('client', keys.client, fromClient.subarray(helloEnd));
    read('server', keys.server, fromServer.subarray(ciphertextsEnd + HASH));
    return;
  }
  console.log(`eve: no key found among ${tried} candidates`);
}

const [listenPort, serverPort, flag] = process.argv.slice(2);
if (!listenPort || !serverPort) {
  console.error('usage: node eve.ts LISTEN_PORT SERVER_PORT [--once]');
  process.exitCode = 2;
} else {
  const tap = createServer((client) => {
    const server = connect(Number(serverPort), '127.0.0.1');
    const fromClient: Buffer[] = [];
    const fromServer: Buffer[] = [];
    client.on('data', (chunk: Buffer) => (fromClient.push(chunk), server.write(chunk)));
    server.on('data', (chunk: Buffer) => (fromServer.push(chunk), client.write(chunk)));
    client.on('end', () => server.end());
    server.on('end', () => client.end());
    client.on('error', () => server.destroy());
    server.on('error', () => client.destroy());
    server.on('close', () => {
      try {
        attack(Buffer.concat(fromClient), Buffer.concat(fromServer));
      } catch (error) {
        console.log(`eve: ${(error as Error).message}`);
      }
      if (flag === '--once') tap.close();
    });
  });
  tap.listen(Number(listenPort), '127.0.0.1', () => console.error(`eve: listening on 127.0.0.1:${listenPort}`));
}
