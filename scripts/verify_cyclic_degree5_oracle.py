#!/usr/bin/env python3
"""Finite cyclic and degree-five checks.

Default mode tests 60 subsets and nine exact witness comparisons.
With --anchors, require CaDiCaL and drat-trim for all interval upper bounds.
The solver and checker must both succeed for an external bound to pass.
"""
from __future__ import annotations

import argparse
import math
import os
import random
import shutil
import subprocess
import tempfile
import time


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_prime_half_window_variance() -> None:
    """Direct brute-force check of 4*p*sum(X^2) = 4*(p-1)*s^2*k^2 + (p-1)*(p+1)*k*(p-k) over AGL(1, F_p)."""
    random.seed(142)
    for p in [5, 7, 11, 13, 17, 19]:
        s = (p - 1) // 2
        for _ in range(10):
            k = random.randint(0, p)
            A = set(random.sample(range(p), k))
            sum_x = 0
            sum_x2 = 0
            for u in range(1, p):
                for b in range(p):
                    x = sum(1 for i in range(s) if ((u * i + b) % p) in A)
                    sum_x += x
                    sum_x2 += x * x
            require(sum_x == (p - 1) * s * k, 'Check failed: sum_x == (p - 1) * s * k')
            lhs = 4 * p * sum_x2
            rhs = 4 * (p - 1) * (s * s) * (k * k) + (p - 1) * (p + 1) * k * (p - k)
            require(lhs == rhs, f"Variance mismatch at p={p}, k={k}: {lhs} != {rhs}")


def verify_degree5_witnesses() -> None:
    require(8**5 == 32768 < 33614 == 2 * 7**5, 'Check failed: 8**5 == 32768 < 33614 == 2 * 7**5')
    require(2 * 7**6 == 235298 < 262144 == 8**6, 'Check failed: 2 * 7**6 == 235298 < 262144 == 8**6')
    witnesses = [
        (20, 9,  [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20]),
        (25, 10, [1, 2, 3, 4, 6, 7, 8, 9, 17, 18, 19, 20, 22, 23, 24, 25]),
        (30, 12, [1, 2, 3, 4, 7, 8, 9, 10, 11, 21, 22, 23, 24, 27, 28, 29, 30]),
        (35, 13, [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35]),
        (40, 15, [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40]),
        (45, 16, [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45]),
        (50, 16, [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 34, 35, 36, 37, 38, 39, 45, 46, 47, 48, 49, 50]),
        (54, 18, [1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 36, 37, 38, 40, 41, 42, 43, 49, 50, 51, 52, 53, 54]),
        (60, 19, [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 17, 18, 19, 38, 40, 41, 43, 44, 45, 51, 53, 54, 55, 56, 58, 59, 60]),
    ]
    c = math.log2(8.0 / 7.0)
    require([(n, r) for n, r, _ in witnesses] == BENCHMARKS, "witness table changed")
    for N, r3N, B in witnesses:
        require(len(B) == len(set(B)) and all(1 <= x <= N for x in B), 'Check failed: len(B) == len(set(B)) and all(1 <= x <= N for x in B)')
        S = set(B)
        deg = {x: 0 for x in B}
        e = 0
        for i in range(len(B)):
            for j in range(i + 1, len(B)):
                z = 2 * B[j] - B[i]
                if z in S:
                    e += 1
                    deg[B[i]] += 1
                    deg[B[j]] += 1
                    deg[z] += 1
        md = max(deg.values())
        require(md <= 5, 'Check failed: md <= 5')
        require((2 ** len(B)) * (7 ** e) > (2 ** r3N) * (8 ** e), 'Check failed: (2 ** len(B)) * (7 ** e) > (2 ** r3N) * (8 ** e)')
        sc = len(B) - c * e
        print(f"  N={N:2d} (benchmark={r3N:2d}): |B|={len(B):2d}, e={e:2d}, maxDeg={md}, score={sc:.3f}, ratio={sc/r3N:.4f} [EXACT INT OK]")


def verify_r3_anchor(cadical: str, drat_trim: str, N: int, R: int) -> float:
    """Prove UNSAT for 3-AP-free subset of [1..N] of size >= R + 1 using CaDiCaL + drat-trim."""
    clauses: list[list[int]] = []
    for a in range(1, N + 1):
        for d in range(1, (N - a) // 2 + 1):
            clauses.append([-a, -(a + d), -(a + 2 * d)])
    M = N - (R + 1)
    nxt = N + 1
    s: dict[tuple[int, int], int] = {}
    for i in range(1, N):
        for j in range(1, M + 1):
            s[(i, j)] = nxt
            nxt += 1
    for i in range(1, N + 1):
        if i < N and M >= 1:
            clauses.append([i, s[(i, 1)]])
        if 1 < i < N:
            for j in range(1, M + 1):
                clauses.append([-s[(i - 1, j)], s[(i, j)]])
            for j in range(2, M + 1):
                clauses.append([i, -s[(i - 1, j - 1)], s[(i, j)]])
        if i > 1 and M >= 1:
            clauses.append([i, -s[(i - 1, M)]])
    with tempfile.TemporaryDirectory() as td:
        cnf = os.path.join(td, "r3.cnf")
        drat = os.path.join(td, "r3.drat")
        with open(cnf, "w", encoding="utf-8") as f:
            f.write(f"p cnf {nxt - 1} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        t0 = time.perf_counter()
        res = subprocess.run([cadical, "--binary=false", cnf, drat], capture_output=True, text=True, check=False)
        el = time.perf_counter() - t0
        require(res.returncode == 20, f"Expected UNSAT for r_3({N}) >= {R+1}, got {res.returncode}")
        require(os.path.isfile(drat) and os.path.getsize(drat) > 0, "missing proof")
        vr = subprocess.run([drat_trim, cnf, drat], capture_output=True, text=True, check=False)
        require(vr.returncode == 0 and "s VERIFIED" in vr.stdout.splitlines(),
                f"drat-trim rejected the N={N} certificate")
        return el


BENCHMARKS = [(20, 9), (25, 10), (30, 12), (35, 13), (40, 15), (45, 16),
              (50, 16), (54, 18), (60, 19)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchors", action="store_true",
                        help="also check all twelve external UNSAT proofs")
    args = parser.parse_args()
    verify_prime_half_window_variance()
    print("Verified 60 deterministic samples, using every affine map for each sample.")
    verify_degree5_witnesses()
    print("Verified nine integer comparisons against the listed benchmarks.")
    if not args.anchors:
        print("Scope: no interval upper bounds tested. Use --anchors for the external proofs.")
        return
    cadical, drat = shutil.which("cadical"), shutil.which("drat-trim")
    require(cadical and drat, "--anchors requires cadical and drat-trim on PATH")
    for n, r in sorted([(8, 4), (23, 9), (29, 11)] + BENCHMARKS):
        elapsed = verify_r3_anchor(cadical, drat, n, r)
        print(f"Checked DRAT proof for r_3({n}) <= {r} ({elapsed:.2f}s solver)", flush=True)


if __name__ == "__main__":
    main()
