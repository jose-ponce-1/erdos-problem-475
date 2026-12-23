"""Orbit-reduced solver for Erdős Problem #475 (valid orderings in F_p \\ {0}).

Exploits multiplicative group symmetry F_p^x:
  If `l` is a valid ordering of `A`, then `(c * x) mod p` is a valid ordering
  of `c * A` for every `c in {1, ..., p - 1}`.

Because `475.lean` currently only certifies `p < 8` (via O(t!) brute force),
orbit reduction + fast bitmask DFS easily certifies all subsets for p <= 13
and the exact open size gaps at p = 17 (t = 13: 35 orbits) and
p = 19 (t in {13, 14, 15}: 694 orbits).
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import time
from pathlib import Path

from experiments.p475_fp_orderings.verifier import is_valid_ordering


def canonical_orbit_rep(p: int, subset: tuple[int, ...]) -> tuple[int, ...]:
    """Return the lexicographically smallest F_p^x-dilation of `subset`."""
    best: tuple[int, ...] | None = None
    for c in range(1, p):
        dilated = tuple(sorted((c * x) % p for x in subset))
        if best is None or dilated < best:
            best = dilated
    assert best is not None
    return best


def find_valid_ordering(
    p: int,
    subset: tuple[int, ...],
    max_restarts: int = 32,
    node_budget: int = 2000,
) -> list[int] | None:
    """Find a valid ordering of `subset` modulo prime `p` via bitmask DFS.

    Uses bounded randomized restarts first (solves typical instances in <0.1ms
    without getting trapped in deep dead-end subtrees), falling back to full
    exact DFS if restarts exhaust their budget.
    """
    elems = list(subset)
    t = len(elems)
    if t == 0:
        return []
    if t == 1:
        return elems if elems[0] % p != 0 else None

    rng = random.Random(hash((p, subset)) & 0xFFFFFFFF)

    def run_dfs(order: list[int], budget: int | None) -> list[int] | None:
        result: list[int] = [0] * t
        used_elem = [False] * t
        nodes = 0

        def dfs(depth: int, cur_sum: int, used_sums_mask: int) -> bool:
            nonlocal nodes
            if depth == t:
                return True
            if budget is not None:
                nodes += 1
                if nodes > budget:
                    return False
            for i in range(t):
                if used_elem[i]:
                    continue
                nxt_sum = (cur_sum + order[i]) % p
                bit = 1 << nxt_sum
                if used_sums_mask & bit:
                    continue
                used_elem[i] = True
                result[depth] = order[i]
                if dfs(depth + 1, nxt_sum, used_sums_mask | bit):
                    return True
                used_elem[i] = False
            return False

        return result if dfs(0, 0, 0) else None

    # Phase 1: fast bounded DFS with deterministic + randomized element orders
    candidate = list(elems)
    for attempt in range(max_restarts):
        if attempt > 0:
            rng.shuffle(candidate)
        ans = run_dfs(candidate, node_budget)
        if ans is not None:
            return ans

    # Phase 2: exact exhaustive DFS fallback
    return run_dfs(elems, None)


def verify_prime_size_orbits(p: int, t: int) -> dict:
    """Verify every F_p^x-orbit of size-`t` subsets of {1, ..., p - 1}."""
    t0 = time.perf_counter()
    if t <= 0 or t >= p:
        raise ValueError(f"Subset size t={t} must satisfy 1 <= t <= p - 1")

    # Every nonempty F_p^x-orbit contains a representative with `1` in the subset
    orbits: set[tuple[int, ...]] = set()
    rest = range(2, p)
    for comb in itertools.combinations(rest, t - 1):
        rep = canonical_orbit_rep(p, (1, *comb))
        orbits.add(rep)

    sorted_orbits = sorted(orbits)
    witnesses: list[dict] = []
    counterexamples: list[list[int]] = []

    for rep in sorted_orbits:
        ordering = find_valid_ordering(p, rep)
        if ordering is None or not is_valid_ordering(p, rep, ordering):
            counterexamples.append(list(rep))
        else:
            witnesses.append({"subset": list(rep), "ordering": ordering})

    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "prime": p,
        "subset_size": t,
        "orbit_count": len(sorted_orbits),
        "all_verified": len(counterexamples) == 0,
        "counterexamples": counterexamples,
        "elapsed_seconds": elapsed,
        "witnesses": witnesses,
    }


def verify_prime_all_orbits(p: int) -> dict:
    """Verify ALL nonempty subsets of F_p \\ {0} via multiplicative orbits."""
    t0 = time.perf_counter()
    size_reports = []
    total_orbits = 0
    all_ok = True

    for t in range(1, p):
        rep = verify_prime_size_orbits(p, t)
        total_orbits += rep["orbit_count"]
        all_ok = all_ok and rep["all_verified"]
        size_reports.append(rep)

    # Spot-check dilation invariance on every orbit witness for small primes
    dilation_checks = 0
    for sr in size_reports:
        for w in sr["witnesses"][:10]:
            for c in (1, 2, p - 1):
                if c >= p:
                    continue
                dil_sub = {(c * x) % p for x in w["subset"]}
                dil_ord = [(c * x) % p for x in w["ordering"]]
                assert is_valid_ordering(p, dil_sub, dil_ord)
                dilation_checks += 1

    return {
        "prime": p,
        "all_verified": all_ok,
        "total_orbits": total_orbits,
        "dilation_checks_passed": dilation_checks,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
        "by_size": [
            {
                "t": sr["subset_size"],
                "orbits": sr["orbit_count"],
                "all_verified": sr["all_verified"],
                "elapsed_seconds": sr["elapsed_seconds"],
            }
            for sr in size_reports
        ],
        "size_reports": size_reports,
    }


def run_default_certificates(output_path: Path) -> dict:
    """Certify p in {2,3,5,7,11,13} completely, plus open gaps p=17 (t=13) & p=19 (t=13..15)."""
    full_primes = {}
    for p in (2, 3, 5, 7, 11, 13):
        rep = verify_prime_all_orbits(p)
        full_primes[str(p)] = {
            "prime": rep["prime"],
            "all_verified": rep["all_verified"],
            "total_orbits": rep["total_orbits"],
            "elapsed_seconds": rep["elapsed_seconds"],
            "by_size": rep["by_size"],
        }

    # Exact theoretically open size gaps (t > 12 and t < p - 3):
    p17_t13 = verify_prime_size_orbits(17, 13)
    p19_gaps = {
        str(t): verify_prime_size_orbits(19, t) for t in (13, 14, 15)
    }

    summary = {
        "problem": 475,
        "description": "Multiplicative-orbit witnesses for Erdős #475 beyond FormalConjectures p < 8",
        "full_primes_verified": full_primes,
        "p17_t13_open_gap": p17_t13,
        "p19_open_gaps_summary": {
            t: {
                "orbit_count": data["orbit_count"],
                "all_verified": data["all_verified"],
                "elapsed_seconds": data["elapsed_seconds"],
            }
            for t, data in p19_gaps.items()
        },
        "p19_t13_sample_witnesses": p19_gaps["13"]["witnesses"][:15],
    }

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(
        json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description="Orbit-reduced solver for Erdős #475.")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("experiments/p475_fp_orderings/certificates_p11_to_p19.json"),
    )
    args = parser.parse_args()
    summary = run_default_certificates(args.output)
    print(
        json.dumps(
            {
                "full_primes": {
                    k: {"orbits": v["total_orbits"], "ok": v["all_verified"]}
                    for k, v in summary["full_primes_verified"].items()
                },
                "p17_t13": {
                    "orbits": summary["p17_t13_open_gap"]["orbit_count"],
                    "ok": summary["p17_t13_open_gap"]["all_verified"],
                },
                "p19_open_gaps": summary["p19_open_gaps_summary"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
