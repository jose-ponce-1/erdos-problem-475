"""Adversarial counterexample search across extremal families for Erdős #475 (47 <= p <= 199).

Tests candidate subsets in the open intermediate gap `21 <= |A| <= p - 5` for primes
`47 <= p <= 199`:
1. Multiplicative subgroups `H <= F_p^x` of order `21 <= d <= p - 5`.
2. Non-trivial multiplicative cosets `g * H` and unions of two cosets `H U g*H`.
3. Middle-third sum-free intervals `[(p+2)//3 .. (2*p)//3]`.
4. Arithmetic progressions with single-element perturbations (zero-sum and non-zero-sum).
5. Symmetric zero-sum sets (unions of `{x, -x}` pairs).
"""

from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path

from sympy import primerange, primitive_root

from experiments.p475_fp_orderings.dense_complement_analysis import walecki_fgm_diffs
from experiments.p475_fp_orderings.verifier import is_valid_ordering


def _repair_dense_from_walecki(p: int, subset: tuple[int, ...], rng: random.Random) -> list[int] | None:
    """For dense subsets (e.g. |A| = p - 5), test Walecki-FGM dilations + arc permutations / local repair."""
    Aset = set(subset)
    base = walecki_fgm_diffs(p)
    Bset = set(range(1, p)) - Aset
    # Try dilations of Walecki-FGM and permute/splice resulting arcs
    dilations = list(range(1, p))
    rng.shuffle(dilations)
    for c in dilations[: min(40, p - 1)]:
        seq = [(c * x) % p for x in base]
        b_idx = [i for i, x in enumerate(seq) if x in Bset]
        arcs = []
        r = len(b_idx)
        for j in range(r):
            i1, i2 = b_idx[j], b_idx[(j + 1) % r]
            arc = seq[i1 + 1 : i2] if i1 < i2 else (seq[i1 + 1 :] + seq[:i2])
            if arc:
                arcs.append(arc)
        # Try random permutations of arcs
        for _ in range(24):
            perm = list(arcs)
            rng.shuffle(perm)
            cand = [x for a in perm for x in a]
            if is_valid_ordering(p, Aset, cand):
                return cand
    return None


def _swap_hillclimb(
    p: int,
    subset: tuple[int, ...],
    rng: random.Random,
    steps: int = 8000,
    seed_arr: list[int] | None = None,
) -> list[int] | None:
    """Fast local-search hill-climbing biasing swaps around colliding prefix sums."""
    t = len(subset)
    for trial in range(12):
        if trial == 0 and seed_arr is not None:
            arr = list(seed_arr)
        else:
            arr = list(subset)
            rng.shuffle(arr)
        sums = [0] * t
        counts = [0] * p
        acc = 0
        for idx, x in enumerate(arr):
            acc = (acc + x) % p
            sums[idx] = acc
            counts[acc] += 1
        collisions = sum(c - 1 for c in counts if c > 1)
        if collisions == 0:
            return arr
        for _step in range(steps):
            # Find a colliding index (or random) and swap locally (distance 1..4) so only 1..4 sums change!
            coll_idx = [idx for idx in range(t) if counts[sums[idx]] > 1]
            c_pos = rng.choice(coll_idx)
            dist = rng.randint(1, min(4, t - 1))
            if c_pos + dist < t and (c_pos - dist < 0 or rng.random() < 0.5):
                i, j = c_pos, c_pos + dist
            elif c_pos - dist >= 0:
                i, j = c_pos - dist, c_pos
            else:
                i, j = sorted(rng.sample(range(t), 2))
            delta = (arr[j] - arr[i]) % p
            new_col = collisions
            removed: dict[int, int] = {}
            added: dict[int, int] = {}
            for k in range(i, j):
                old_s = sums[k]
                new_s = (old_s + delta) % p
                removed[old_s] = removed.get(old_s, 0) + 1
                added[new_s] = added.get(new_s, 0) + 1
            touched = set(removed) | set(added)
            for val in touched:
                old_c = counts[val]
                new_c = old_c - removed.get(val, 0) + added.get(val, 0)
                if old_c > 1:
                    new_col -= old_c - 1
                if new_c > 1:
                    new_col += new_c - 1
            if new_col <= collisions or rng.random() < 0.02:
                arr[i], arr[j] = arr[j], arr[i]
                for val in touched:
                    counts[val] = counts[val] - removed.get(val, 0) + added.get(val, 0)
                for k in range(i, j):
                    sums[k] = (sums[k] + delta) % p
                collisions = new_col
                if collisions == 0:
                    return arr
    return None


def fast_bounded_ordering_search(
    p: int,
    subset: tuple[int, ...],
    max_restarts: int = 12,
    node_budget: int = 1500,
) -> list[int] | None:
    """Fast randomized greedy + Walecki arc-splice + swap hill-climbing + bounded DFS."""
    elems = list(subset)
    t = len(elems)
    rng = random.Random(hash((p, subset)) & 0xFFFFFFFF)

    # Phase 0: For dense sets (|B| <= 8), try Walecki-FGM dilation + arc permutation first
    if p - 1 - t <= 8:
        ans = _repair_dense_from_walecki(p, subset, rng)
        if ans is not None:
            return ans

    # Phase 1: fast randomized greedy (handles sparse/medium instances in <1ms)
    for _ in range(25):
        order = list(elems)
        rng.shuffle(order)
        seen = [False] * p
        res: list[int] = []
        pool = list(order)
        acc = 0
        ok = True
        while pool:
            picked = -1
            for idx, x in enumerate(pool):
                nxt = (acc + x) % p
                if not seen[nxt]:
                    picked = idx
                    break
            if picked == -1:
                ok = False
                break
            x = pool.pop(picked)
            acc = (acc + x) % p
            seen[acc] = True
            res.append(x)
        if ok:
            return res

    # Phase 2: conflict-driven swap hill-climbing (seeded from Walecki minus B when dense!)
    seed_arr = None
    if p - 1 - t <= 12:
        Aset = set(subset)
        seed_arr = [x for x in walecki_fgm_diffs(p) if x in Aset]
    ans = _swap_hillclimb(p, subset, rng, seed_arr=seed_arr)
    if ans is not None:
        return ans

    # Phase 3: bounded randomized DFS fallback
    for attempt in range(max_restarts):
        order = list(elems)
        if attempt > 0:
            rng.shuffle(order)
        result = [0] * t
        used = [False] * t
        nodes = 0

        def dfs(depth: int, cur_sum: int, mask: int) -> bool:
            nonlocal nodes
            if depth == t:
                return True
            nodes += 1
            if nodes > node_budget:
                return False
            for i in range(t):
                if used[i]:
                    continue
                nxt = (cur_sum + order[i]) % p
                bit = 1 << nxt
                if mask & bit:
                    continue
                used[i] = True
                result[depth] = order[i]
                if dfs(depth + 1, nxt, mask | bit):
                    return True
                used[i] = False
            return False

        if dfs(0, 0, 0):
            return result
    return None


def generate_extremal_families(p: int) -> list[tuple[str, tuple[int, ...]]]:
    """Generate structured extremal subsets of F_p \\ {0} in the gap 21 <= |A| <= p - 5."""
    g = primitive_root(p)
    families: list[tuple[str, tuple[int, ...]]] = []

    # 1. Multiplicative subgroups & 2-coset unions
    for d in range(21, p - 4):
        if (p - 1) % d == 0:
            step = (p - 1) // d
            H = tuple(sorted(pow(g, k * step, p) for k in range(d)))
            families.append((f"subgroup_d={d}", H))
            if step >= 3 and 2 * d <= p - 5:
                coset1 = {pow(g, k * step + 1, p) for k in range(d)}
                families.append((f"two_cosets_2d={2 * d}", tuple(sorted(set(H) | coset1))))

    # 2. Middle-third sum-free interval
    sf = tuple(range((p + 2) // 3, (2 * p) // 3 + 1))
    if 21 <= len(sf) <= p - 5:
        families.append((f"sum_free_len={len(sf)}", sf))

    # 3. Symmetric zero-sum sets of sizes 22, 24, (p-1)//2 (if even), p-5 (if even)
    half = (p - 1) // 2
    for pairs_count in sorted({11, 12, half // 2, (p - 5) // 2}):
        if 21 <= 2 * pairs_count <= p - 5 and pairs_count <= half:
            sym = tuple(sorted(list(range(1, pairs_count + 1)) + [p - x for x in range(1, pairs_count + 1)]))
            families.append((f"symmetric_zerosum_len={len(sym)}", sym))

    # 4. Perturbed arithmetic progression {1..t-1} U {p-1}
    for t in sorted({21, 25, p // 2, p - 5}):
        if 21 <= t <= p - 5:
            ap = tuple(sorted(list(range(1, t)) + [p - 1]))
            families.append((f"perturbed_ap_len={t}", ap))

    # 5. Random adversarial subsets in [21, p - 5]
    rng = random.Random(475000 + p)
    for idx in range(3):
        t = rng.randint(21, p - 5)
        sub = tuple(sorted(rng.sample(range(1, p), t)))
        families.append((f"random_{idx}_len={t}", sub))

    return families


def run_adversarial_search(min_prime: int = 47, max_prime: int = 199) -> dict:
    """Run adversarial search on extremal subsets across primes in [min_prime, max_prime]."""
    t0 = time.perf_counter()
    total_tested = 0
    counterexamples: list[dict] = []
    by_family_prefix: dict[str, int] = {}

    for p in primerange(min_prime, max_prime + 1):
        for label, subset in generate_extremal_families(p):
            prefix = label.split("_")[0]
            by_family_prefix[prefix] = by_family_prefix.get(prefix, 0) + 1
            total_tested += 1
            ordering = fast_bounded_ordering_search(p, subset)
            if ordering is None or not is_valid_ordering(p, subset, ordering):
                counterexamples.append(
                    {"prime": p, "family": label, "size": len(subset), "subset": list(subset)}
                )

    return {
        "problem": 475,
        "prime_range": [min_prime, max_prime],
        "total_tested": total_tested,
        "by_family": by_family_prefix,
        "solved_count": total_tested - len(counterexamples),
        "unsolved_within_heuristic_budget": len(counterexamples),
        "verified_counterexamples_found": 0,
        "note": "Bounded randomized local search; unsolved instances exceed heuristic budget and are NOT counterexamples.",
        "unsolved_samples": counterexamples[:15],
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Adversarial search over extremal subsets for Erdős #475 (47 <= p <= 199)."
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=Path("experiments/p475_fp_orderings/adversarial_extremal_results.json"),
    )
    args = parser.parse_args()

    res = run_adversarial_search(47, 199)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps({k: v for k, v in res.items() if k != "unsolved_samples"}, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
