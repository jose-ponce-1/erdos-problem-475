"""Closed-form Walecki-FGM construction & analysis for Erdős Problem #475 dense frontier.

Proves and verifies the zero-search deterministic construction for every prime `p`
and every subset `A ⊆ F_p \\ {0}` with `p ≤ |A| + 4` (i.e., `|A| ∈ {p-1, p-2, p-3, p-4}`,
corresponding to missing nonzero complement `B = (F_p \\ {0}) \\ A` of size `|B| ∈ {0, 1, 2, 3}`).

Key algebraic ingredients (matching the Lean 4 formalization in `lean_verifier`):
1. Walecki-FGM rotational terrace for odd `p = 2m + 1`:
   - `alpha[i] = 1 + i//2` (i even) else `m - (i-1)//2` (0 <= i < m).
   - `v[i] = alpha[i]` (0 <= i < m), `v[m + j] = alpha[m - 1 - j] + m` (0 <= j < m).
   - Differences `z[i] = (v[(i+1) % (2m)] - v[i]) % p` visit every element of `F_p^x` once
     with total sum `0 mod p`.
2. For `0 <= i <= m - 3`, `z[i] + z[i+1] ≡ (-1)^i = ±1 (mod p)`, and similarly for
   `m <= j <= 2m - 3`, `z[j] + z[j+1] ≡ (-1)^j = ±1 (mod p)`.
3. For `|B| = 3` (`|A| = p - 4`, `p >= 11`):
   - At least one ordered pair `(u, v)` from `B` has ratio `rho = v * u^-1 ∉ {-1, -3, -3^-1}`
     (otherwise normalizing by one element forces `p | 2, 4, 6, 10, or 28`, impossible for `p >= 11`).
   - Either `d = ((rho + 1)^-1) % p` or `d' = ((rho^-1 + 1)^-1) % p = (1 - d) % p` lies in
     `{2, ..., m - 1}`, giving `i = m - 1 - d ∈ {0, ..., m - 3}` and `c = u * z[i]^-1`
     with `c * z[i] = u`, `c * z[i+1] = v`, and `c * z[k] = w` for the third element `w ∈ B`.
   - Exact zero-search parity predicate:
       `use_pos_c(m, i, k) := (i % 2 == k % 2) or (k == m - 1)`.
     If True, use dilation `+c` at `(i, k)` with 2-arc splice `L2 ++ L1`.
     If False, use dilation `-c` at `(i' = 2m - 3 - i, k')` with 2-arc splice `L2' ++ L1'`.
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import time
from pathlib import Path

from sympy import primerange

from experiments.p475_fp_orderings.orbit_solver import canonical_orbit_rep
from experiments.p475_fp_orderings.verifier import is_valid_ordering


def walecki_terrace_vertices(m: int) -> list[int]:
    """Return the 2m Walecki-FGM terrace vertices in {1, ..., 2m} for p = 2m + 1."""
    alpha = [(1 + i // 2) if (i % 2 == 0) else (m - (i - 1) // 2) for i in range(m)]
    return alpha + [x + m for x in reversed(alpha)]


def walecki_fgm_diffs(p: int) -> list[int]:
    """Return the Walecki-FGM rotational sequencing of F_p \\ {0} for prime p."""
    if p == 2:
        return [1]
    m = (p - 1) // 2
    v = walecki_terrace_vertices(m)
    n = 2 * m
    return [(v[(i + 1) % n] - v[i]) % p for i in range(n)]


def order_card_le_three(p: int, subset: set[int]) -> list[int]:
    """Closed-form valid ordering for any subset A ⊆ F_p \\ {0} with |A| <= 3."""
    elems = sorted(subset)
    t = len(elems)
    if t <= 2:
        return elems
    if t == 3:
        a, b, c = elems
        if (b + c) % p == 0:
            return [b, a, c]
        return [a, b, c]
    raise ValueError(f"Expected |A| <= 3, got {t}")


def use_pos_c(m: int, i: int, k: int) -> bool:
    """Exact deterministic arithmetic predicate selecting +c vs -c for |A| = p - 4."""
    return (i % 2 == k % 2) or (k == m - 1)


def splice_l2_l1(seq: list[int], j: int, k: int) -> list[int]:
    """Rotate `seq` so indices (j, j+1) are at (0, 1), delete {0, 1, t}, return L2 ++ L1."""
    n = len(seq)
    rot = seq[j:] + seq[:j]
    t = (k - j) % n
    assert 2 <= t <= n - 1, f"Invalid third index t={t} for j={j}, k={k}, n={n}"
    l1 = rot[2:t]
    l2 = rot[t + 1 :]
    return l2 + l1


def construct_dense_ordering(p: int, subset: set[int]) -> list[int]:
    """Deterministic zero-search valid ordering for any prime p and A ⊆ F_p \\ {0} with p <= |A| + 4."""
    A = {x % p for x in subset}
    if 0 in A:
        raise ValueError("0 must not belong to A")
    if p > len(A) + 4:
        raise ValueError(f"Expected p <= |A| + 4, got p={p}, |A|={len(A)}")

    if len(A) <= 3:
        return order_card_le_three(p, A)

    # Now |A| >= 4, hence p >= 5 is an odd prime (m >= 2).
    m = (p - 1) // 2
    base = walecki_fgm_diffs(p)
    B = sorted(set(range(1, p)) - A)
    r = len(B)

    if r == 0:
        # |A| = p - 1 (Graham 1971)
        return base

    if r == 1:
        # |A| = p - 2 (Bode-Harborth 2005): rotate missing b to end and drop
        b = B[0]
        idx = base.index(b)
        return base[idx + 1 :] + base[:idx]

    if r == 2:
        # |A| = p - 3 (Hicks-Ollis-Schmitt 2019 + zero-sum B = {b, -b})
        b1, b2 = B
        if (b1 + b2) % p == 0:
            # Zero-sum case B = {b1, -b1}: in b1 * base, +-b1 sit at indices m-2 and m
            # separated solely by b1 * m at index m - 1. Output L_big ++ [b1 * m].
            seq = [(b1 * x) % p for x in base]
            l_big = seq[m + 1 :] + seq[: m - 2]
            return l_big + [seq[m - 1]]

        # Non-zero-sum case: rho = b2 / b1 != -1. Place {b1, b2} adjacent in c * base.
        rho = (b2 * pow(b1, -1, p)) % p
        neg3 = (p - 3) % p
        neg3_inv = pow(neg3, -1, p)
        if rho == neg3:
            # Adjacent at (2m - 1, 0): z[2m-1] = p - m, z[0] = m - 1
            c = (b1 * pow(base[2 * m - 1], -1, p)) % p
            seq = [(c * x) % p for x in base]
            return seq[1 : 2 * m - 1]
        if rho == neg3_inv:
            c = (b2 * pow(base[2 * m - 1], -1, p)) % p
            seq = [(c * x) % p for x in base]
            return seq[1 : 2 * m - 1]

        d = pow((rho + 1) % p, -1, p)
        if 2 <= d <= m - 1:
            u = b1
        else:
            d = (1 - d) % p
            u = b2
        assert 2 <= d <= m - 1
        i = m - 1 - d
        c = (u * pow(base[i], -1, p)) % p
        seq = [(c * x) % p for x in base]
        # Delete adjacent pair (i, i+1): single contiguous arc
        return seq[i + 2 :] + seq[:i]

    if r == 3:
        # |A| = p - 4 (New unconditional all-primes theorem, p >= 11 since |A| >= 4 => p >= 8)
        assert p >= 11
        neg1 = p - 1
        neg3 = p - 3
        neg3_inv = pow(neg3, -1, p)
        bad_ratios = {neg1, neg3, neg3_inv}

        chosen: tuple[int, int, int] | None = None
        for u, v in itertools.combinations(B, 2):
            rho = (v * pow(u, -1, p)) % p
            if rho not in bad_ratios:
                w = next(x for x in B if x != u and x != v)
                chosen = (u, v, w)
                break
        assert chosen is not None, f"3-ratio obstruction failed for p={p}, B={B}"
        u, v, w = chosen
        rho = (v * pow(u, -1, p)) % p
        d = pow((rho + 1) % p, -1, p)
        if not (2 <= d <= m - 1):
            u, v = v, u
            d = (1 - d) % p
        assert 2 <= d <= m - 1
        i = m - 1 - d
        assert 0 <= i <= m - 3

        c = (u * pow(base[i], -1, p)) % p
        w_unscaled = (w * pow(c, -1, p)) % p
        k = base.index(w_unscaled)
        assert k not in (i, i + 1)

        if use_pos_c(m, i, k):
            seq = [(c * x) % p for x in base]
            return splice_l2_l1(seq, i, k)

        # Otherwise use -c at antipodal index i' = 2m - 3 - i
        ip = 2 * m - 3 - i
        kp = (m - 1) if k == 2 * m - 1 else (2 * m - 2 - k)
        c_neg = (p - c) % p
        seq_neg = [(c_neg * x) % p for x in base]
        return splice_l2_l1(seq_neg, ip, kp)

    raise AssertionError(f"Unreachable complement size r={r}")


def verify_all_ik_triples(max_prime: int = 151) -> dict:
    """Verify the unified parity splice lemma across ALL (p, i, k) for 11 <= p <= max_prime."""
    t0 = time.perf_counter()
    checked = 0
    failures = 0
    primes_checked = []

    for p in primerange(11, max_prime + 1):
        m = (p - 1) // 2
        base = walecki_fgm_diffs(p)
        primes_checked.append(p)
        for i in range(0, m - 2):
            for k in range(2 * m):
                if k in (i, i + 1):
                    continue
                checked += 1
                A = set(range(1, p)) - {base[i], base[i + 1], base[k]}
                if use_pos_c(m, i, k):
                    cand = splice_l2_l1(base, i, k)
                else:
                    ip = 2 * m - 3 - i
                    kp = (m - 1) if k == 2 * m - 1 else (2 * m - 2 - k)
                    cand = [(-x) % p for x in splice_l2_l1(base, ip, kp)]
                if not is_valid_ordering(p, A, cand):
                    failures += 1

    return {
        "max_prime": max_prime,
        "primes_count": len(primes_checked),
        "triples_checked": checked,
        "failures": failures,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def verify_all_dense_orbits(max_prime: int = 73) -> dict:
    """Exhaustively verify `construct_dense_ordering` on ALL F_p^x-orbits for |B| in {0,1,2,3}."""
    t0 = time.perf_counter()
    total_orbits = 0
    failures = 0
    per_prime: dict[str, dict] = {}

    for p in primerange(2, max_prime + 1):
        p_orbits = 0
        # Test |B| = 0, 1, 2, 3 whenever p - 1 - r >= 0
        for r in range(4):
            t = p - 1 - r
            if t < 0:
                continue
            if r == 0:
                orbits_B = [()]
            elif r == 1:
                orbits_B = [(1,)]
            else:
                orbits_B = sorted(
                    {
                        canonical_orbit_rep(p, (1, *comb))
                        for comb in itertools.combinations(range(2, p), r - 1)
                    }
                )
            for B in orbits_B:
                A = set(range(1, p)) - set(B)
                cand = construct_dense_ordering(p, A)
                p_orbits += 1
                total_orbits += 1
                if not is_valid_ordering(p, A, cand):
                    failures += 1
        per_prime[str(p)] = {"orbits_checked": p_orbits}

    return {
        "max_prime": max_prime,
        "total_orbits_checked": total_orbits,
        "failures": failures,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
        "primes_count": len(per_prime),
    }


def verify_large_prime_samples(
    primes: tuple[int, ...] = (257, 1009, 4999, 9973),
    samples_per_prime: int = 50,
    seed: int = 20261222,
) -> dict:
    """Stress-test `construct_dense_ordering` on random 3-complements for large primes."""
    rng = random.Random(seed)
    t0 = time.perf_counter()
    checked = 0
    failures = 0
    for p in primes:
        full = set(range(1, p))
        for _ in range(samples_per_prime):
            B = set(rng.sample(range(1, p), 3))
            A = full - B
            cand = construct_dense_ordering(p, A)
            checked += 1
            if not is_valid_ordering(p, A, cand):
                failures += 1
    return {
        "primes": list(primes),
        "samples_checked": checked,
        "failures": failures,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify closed-form Walecki-FGM construction for Erdős #475 (p <= |A| + 4)."
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("experiments/p475_fp_orderings/dense_complement_results.json"),
    )
    args = parser.parse_args()

    report = {
        "problem": 475,
        "theorem": "Unconditional closed-form ordering for p <= |A| + 4 (|B| in {0, 1, 2, 3})",
        "all_ik_triples_11_to_151": verify_all_ik_triples(151),
        "all_dense_orbits_2_to_73": verify_all_dense_orbits(73),
        "large_prime_samples": verify_large_prime_samples(),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    total_failures = (
        report["all_ik_triples_11_to_151"]["failures"]
        + report["all_dense_orbits_2_to_73"]["failures"]
        + report["large_prime_samples"]["failures"]
    )
    return 0 if total_failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
