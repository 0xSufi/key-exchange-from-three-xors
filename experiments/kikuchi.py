#!/usr/bin/env python3
"""Spectral (Kikuchi) distinguisher for Goldreich's generator with P5.

P5(x) = x_a + x_b + x_c + x_d x_e (mod 2).  Each output agrees with the 3-XOR
x_a + x_b + x_c with probability 3/4.  Two outputs whose 3-sets share exactly one
position give a 4-XOR whose right side y_i + y_j is correct with probability 5/8.
The level-l Kikuchi matrix is indexed by l-subsets S of [n]; K[S,T] is the sum of
(-1)^(y_i+y_j) over derived 4-sets C with S xor T = C.  The statistic is the
largest eigenvalue.  It is calibrated on the SAME graph with fresh uniform y,
which is something the attacker can do.

usage: kikuchi.py n exponent level graphs trials [seed]
"""
import sys, itertools, math, time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh

n = int(sys.argv[1]); expo = float(sys.argv[2]); L = int(sys.argv[3])
G = int(sys.argv[4]); T = int(sys.argv[5])
seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
m = round(n ** expo)
rng = np.random.default_rng(seed)

binom = np.array([[math.comb(a, b) for b in range(L + 1)] for a in range(n + 1)], dtype=np.int64)

def rank(sets):
    """Combinatorial rank of the rows of an int array of sorted l-subsets."""
    r = np.zeros(sets.shape[0], dtype=np.int64)
    for i in range(sets.shape[1]):
        r += binom[sets[:, i], i + 1]
    return r

def graph():
    return np.array([rng.choice(n, 5, replace=False) for _ in range(m)])

def derived(idx):
    """Pairs of outputs whose 3-sets share exactly one position."""
    by = [[] for _ in range(n)]
    for i in range(m):
        for v in idx[i, :3]:
            by[v].append(i)
    seen = set(); cl = []; pi = []; pj = []
    for v in range(n):
        for i, j in itertools.combinations(by[v], 2):
            if (i, j) in seen:
                continue
            seen.add((i, j))
            c = set(idx[i, :3]) ^ set(idx[j, :3])
            if len(c) == 4:
                cl.append(sorted(c)); pi.append(i); pj.append(j)
    return np.array(cl), np.array(pi), np.array(pj)

def pattern(cl):
    """Rows, columns and clause ids of the nonzero entries."""
    M = cl.shape[0]
    rows = []; cols = []; ids = []
    splits = [(a, tuple(k for k in range(4) if k not in a)) for a in itertools.combinations(range(4), 2)]
    allv = np.arange(n)
    chunk = max(1, 2_000_000 // max(1, math.comb(n - 4, L - 2)))
    for s in range(0, M, chunk):
        c = cl[s:s + chunk]
        mask = np.ones((c.shape[0], n), dtype=bool)
        np.put_along_axis(mask, c, False, axis=1)
        rest = np.broadcast_to(allv, mask.shape)[mask].reshape(c.shape[0], n - 4)
        combs = np.array(list(itertools.combinations(range(n - 4), L - 2)), dtype=np.int64).reshape(math.comb(n - 4, L - 2), L - 2)
        R = rest[:, combs]                                  # (chunk, #R, L-2)
        nR = R.shape[1]
        cid = np.repeat(np.arange(s, s + c.shape[0]), nR)
        for a, b in splits:
            A = np.broadcast_to(c[:, None, list(a)], (c.shape[0], nR, 2))
            B = np.broadcast_to(c[:, None, list(b)], (c.shape[0], nR, 2))
            S = np.sort(np.concatenate([A, R], axis=2).reshape(-1, L), axis=1)
            Tt = np.sort(np.concatenate([B, R], axis=2).reshape(-1, L), axis=1)
            rows.append(rank(S).astype(np.int32)); cols.append(rank(Tt).astype(np.int32)); ids.append(cid.astype(np.int32))
    return np.concatenate(rows), np.concatenate(cols), np.concatenate(ids)

def stat(rows, cols, ids, sign, N):
    K = sp.coo_matrix((sign[ids].astype(np.float32), (rows, cols)), shape=(N, N)).tocsr()
    v0 = np.ones(N, dtype=np.float32)
    return float(eigsh(K, k=1, which='LA', tol=1e-3, v0=v0, return_eigenvectors=False)[0])

N = math.comb(n, L)
print(f"n={n} m={m} (n^{expo}) level={L} dim={N}", flush=True)
nul = []; pla = []; wins = 0; tot = 0
for g in range(G):
    t0 = time.time()
    idx = graph()
    cl, pi, pj = derived(idx)
    rows, cols, ids = pattern(cl)
    deg = len(rows) / N
    a = []; b = []
    for t in range(T):
        y = rng.integers(0, 2, m)
        a.append(stat(rows, cols, ids, 1 - 2 * (y[pi] ^ y[pj]), N))
        x = rng.integers(0, 2, n)
        y = x[idx[:, 0]] ^ x[idx[:, 1]] ^ x[idx[:, 2]] ^ (x[idx[:, 3]] & x[idx[:, 4]])
        b.append(stat(rows, cols, ids, 1 - 2 * (y[pi] ^ y[pj]), N))
    a = np.array(a); b = np.array(b)
    auc = float(np.mean(b[:, None] > a[None, :]))
    print(f" graph {g}: 4-clauses={len(cl)} avg-degree={deg:.1f}  random y: {a.mean():.2f}+-{a.std():.2f} (max {a.max():.2f})"
          f"  generator: {b.mean():.2f}+-{b.std():.2f} (min {b.min():.2f})  AUC={auc:.3f}  [{time.time()-t0:.0f}s]", flush=True)
    nul.append(a); pla.append(b)
    wins += int(np.sum(b[:, None] > a[None, :])); tot += a.size * b.size
    # advantage of the test "statistic exceeds every calibration draw on this graph"
adv = np.mean([np.mean(b > a.max()) for a, b in zip(nul, pla)])
print(f"RESULT n={n} m={m} expo={expo} level={L} AUC={wins/tot:.3f} frac_generator_above_all_random={adv:.3f}", flush=True)
