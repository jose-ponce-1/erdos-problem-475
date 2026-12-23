"""Closed-form |A| <= 5, zero-sum complement absorption, and |A| = p - 5 terrace obstruction audit.

Provides deterministic pure-Python implementations and exhaustive verification for:
1. `order_card_le_five`: Closed-form valid ordering for any modulus m >= 2 (prime or composite)
   and any subset A ⊆ {1, ..., m - 1} with |A| <= 5 (matching `erdos_475_card_le_five` in Lean 4).
2. `construct_neg_sum_absorption`: Closed-form valid ordering for any prime p and subset
   A ⊆ F_p \\ {0} with p <= |A| + 5 whenever S = sum(A) mod p != 0 and (-S) mod p not in A
   (matching `erdos_475_dense_ge_sub_five_of_neg_sum_not_mem` in Lean 4).
3. `audit_p5_four_arc_terrace_obstruction`: Exhaustive F_p^x-orbit audit of 4-arc Walecki-FGM
   terrace surgery (all p - 1 dilations x all arc permutations x all arc reversals) and
   4-arc Gordon geometric terrace surgery (all primitive roots g mod p) for |A| = p - 5 (|B| = 4).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from pathlib import Path

from sympy import primerange, primitive_root

from experiments.p475_fp_orderings.dense_complement_analysis import (
    construct_dense_ordering,
    walecki_fgm_diffs,
)
from experiments.p475_fp_orderings.orbit_solver import (
    canonical_orbit_rep,
    find_valid_ordering,
)
from experiments.p475_fp_orderings.verifier import is_valid_ordering


def order_card_le_five(p: int, subset: set[int]) -> list[int]:
    """Deterministic zero-search valid ordering for any modulus p >= 2 and A ⊆ {1..p-1}, |A| <= 5."""
    if p < 2:
        raise ValueError(f"Expected modulus p >= 2, got {p}")
    elems = sorted({int(x) % p for x in subset})
    if 0 in elems:
        raise ValueError("0 must not belong to A")
    k = len(elems)
    if k > 5:
        raise ValueError(f"Expected |A| <= 5, got {k}")
    if k <= 2:
        return elems
    if k == 3:
        a, b, c = elems
        return [b, a, c] if (b + c) % p == 0 else [a, b, c]
    if k == 4:
        total = sum(elems) % p
        x1 = elems[0] if elems[0] != total else elems[1]
        u, v, t = [x for x in elems if x != x1]
        if (u + v) % p == 0:
            return [x1, u, t, v]
        if (u + t) % p != 0:
            return [x1, v, u, t]
        return [x1, u, v, t]

    # k == 5
    total = sum(elems) % p
    x1 = elems[0] if elems[0] != total else elems[1]
    u_set = [x for x in elems if x != x1]
    sp = (total - x1) % p
    assert sp != 0

    zero_pair: tuple[int, int] | None = None
    for a_cand, b_cand in itertools.combinations(u_set, 2):
        if (a_cand + b_cand) % p == 0:
            zero_pair = (a_cand, b_cand)
            break

    if zero_pair is not None:
        a, b = zero_pair
        c, d = [x for x in u_set if x != a and x != b]
    else:
        a, b, c, d = u_set

    if sp == a or sp == d:
        return [x1, c, a, d, b]
    return [x1, a, c, b, d]


def verify_card_le_five_all_moduli(max_mod: int = 17) -> dict:
    """Exhaustively verify `order_card_le_five` across ALL moduli 2 <= m <= max_mod (prime & composite)."""
    t0 = time.perf_counter()
    checked = 0
    failures = 0
    for m in range(2, max_mod + 1):
        for k in range(0, min(6, m)):
            for comb in itertools.combinations(range(1, m), k):
                checked += 1
                sub = set(comb)
                cand = order_card_le_five(m, sub)
                if not is_valid_ordering(m, sub, cand):
                    failures += 1
    return {
        "max_modulus": max_mod,
        "subsets_checked": checked,
        "failures": failures,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def construct_neg_sum_absorption(p: int, subset: set[int]) -> list[int]:
    """Closed-form valid ordering for prime p, A ⊆ F_p \\ {0}, p <= |A| + 5, -sum(A) not in A U {0}."""
    A = {int(x) % p for x in subset}
    if 0 in A:
        raise ValueError("0 must not belong to A")
    if p <= len(A) + 4:
        return construct_dense_ordering(p, A)
    if p > len(A) + 5:
        raise ValueError(f"Expected p <= |A| + 5, got p={p}, |A|={len(A)}")

    total = sum(A) % p
    if total == 0:
        raise ValueError("Zero-sum absorption requires sum(A) != 0 mod p")
    neg_s = (-total) % p
    if neg_s in A:
        raise ValueError("Zero-sum absorption requires -sum(A) not in A")

    l_ext = construct_dense_ordering(p, A | {neg_s})
    assert sum(l_ext) % p == 0
    idx = l_ext.index(neg_s)
    return l_ext[idx + 1 :] + l_ext[:idx]


def verify_neg_sum_absorption_orbits(max_prime: int = 43) -> dict:
    """Exhaustively verify `construct_neg_sum_absorption` on all eligible |B|=4 orbits for 11 <= p <= max_prime."""
    t0 = time.perf_counter()
    orbits_checked = 0
    failures = 0
    primes_checked = []

    for p in primerange(11, max_prime + 1):
        primes_checked.append(p)
        orbits = sorted(
            {
                canonical_orbit_rep(p, (1, *comb))
                for comb in itertools.combinations(range(2, p), 3)
            }
        )
        full = set(range(1, p))
        for b_tuple in orbits:
            b_set = set(b_tuple)
            A = full - b_set
            total = sum(A) % p
            neg_s = (-total) % p
            if total != 0 and neg_s in b_set:
                orbits_checked += 1
                cand = construct_neg_sum_absorption(p, A)
                if not is_valid_ordering(p, A, cand):
                    failures += 1

    return {
        "max_prime": max_prime,
        "primes_count": len(primes_checked),
        "eligible_orbits_checked": orbits_checked,
        "failures": failures,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def _primitive_roots(p: int) -> list[int]:
    g0 = primitive_root(p)
    return [pow(g0, k, p) for k in range(1, p - 1) if math.gcd(k, p - 1) == 1]


def _four_arc_surgery_solvable(p: int, A: set[int], b_set: set[int], seq: list[int]) -> bool:
    """Return True iff deleting b_set from cyclic `seq` yields arcs whose signed permutation is valid."""
    n = len(seq)
    pos = [idx for idx, val in enumerate(seq) if val in b_set]
    j = pos[0]
    rot = seq[j:] + seq[:j]
    t1, t2, t3 = [(idx - j) % n for idx in pos[1:]]
    arcs = [a for a in (rot[1:t1], rot[t1 + 1 : t2], rot[t2 + 1 : t3], rot[t3 + 1 :]) if a]
    k = len(arcs)
    for perm in itertools.permutations(range(k)):
        for revs in itertools.product((False, True), repeat=k):
            cand: list[int] = []
            for r_flag, idx in zip(revs, perm):
                cand.extend(arcs[idx][::-1] if r_flag else arcs[idx])
            if is_valid_ordering(p, A, cand):
                return True
    return False


def audit_p5_four_arc_terrace_obstruction(
    primes: tuple[int, ...] = (11, 13, 17, 19, 23, 29, 31),
) -> dict:
    """Audit 4-arc Walecki-FGM and Gordon geometric terrace surgery across ALL |B|=4 orbits."""
    t0 = time.perf_counter()
    per_prime: dict[str, dict] = {}

    for p in primes:
        base = walecki_fgm_diffs(p)
        roots = _primitive_roots(p)
        gordon_seqs = [[pow(g, j, p) for j in range(p - 1)] for g in roots]
        orbits = sorted(
            {
                canonical_orbit_rep(p, (1, *comb))
                for comb in itertools.combinations(range(2, p), 3)
            }
        )
        full = set(range(1, p))
        walecki_fail_orbits: list[list[int]] = []
        joint_fail_orbits: list[list[int]] = []
        non_terrace_witnesses: dict[str, list[int]] = {}

        for b_tuple in orbits:
            b_set = set(b_tuple)
            A = full - b_set

            w_ok = False
            for c in range(1, p):
                seq = [(c * x) % p for x in base]
                if _four_arc_surgery_solvable(p, A, b_set, seq):
                    w_ok = True
                    break

            if not w_ok:
                walecki_fail_orbits.append(list(b_tuple))
                g_ok = any(_four_arc_surgery_solvable(p, A, b_set, gseq) for gseq in gordon_seqs)
                if not g_ok:
                    joint_fail_orbits.append(list(b_tuple))
                    # Confirm these are terrace obstructions, NOT counterexamples to #475
                    witness = find_valid_ordering(p, tuple(sorted(A)))
                    assert witness is not None and is_valid_ordering(p, A, witness), (
                        f"Unexpected failure to find valid ordering for p={p}, B={b_tuple}"
                    )
                    non_terrace_witnesses[str(list(b_tuple))] = witness

        per_prime[str(p)] = {
            "total_b4_orbits": len(orbits),
            "walecki_4arc_solved": len(orbits) - len(walecki_fail_orbits),
            "walecki_4arc_failures": len(walecki_fail_orbits),
            "walecki_fail_orbits": walecki_fail_orbits,
            "joint_walecki_and_gordon_4arc_failures": len(joint_fail_orbits),
            "joint_fail_orbits": joint_fail_orbits,
            "joint_fail_non_terrace_witnesses_verified": len(non_terrace_witnesses)
            == len(joint_fail_orbits),
        }

    return {
        "primes": list(primes),
        "per_prime": per_prime,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify |A|<=5, zero-sum absorption, and |A|=p-5 4-arc terrace obstructions."
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("experiments/p475_fp_orderings/p5_terrace_and_small_sets_results.json"),
    )
    args = parser.parse_args()

    report = {
        "problem": 475,
        "card_le_five_all_moduli_2_to_17": verify_card_le_five_all_moduli(17),
        "neg_sum_absorption_orbits_11_to_43": verify_neg_sum_absorption_orbits(43),
        "p5_four_arc_terrace_obstruction_11_to_31": audit_p5_four_arc_terrace_obstruction(),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(report, indent=2, ensure_ascii=False))

    ok = (
        report["card_le_five_all_moduli_2_to_17"]["failures"] == 0
        and report["neg_sum_absorption_orbits_11_to_43"]["failures"] == 0
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
