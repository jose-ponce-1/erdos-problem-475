"""Independent pure-Python verifier for Erdős Problem #475 (Graham's conjecture).

Matches `Erdos475.IsValidOrdering` in `FormalConjectures/ErdosProblems/475.lean`:
- Every element of `A` lies in `{1, ..., p - 1}` (nonzero modulo prime `p`).
- `ordering` lists every element of `A` exactly once.
- All nonempty prefix sums `sum(ordering[:m]) mod p` (1 <= m <= len(ordering))
  are pairwise distinct. (Note: a prefix sum equal to `0 mod p` IS allowed.)
"""

from __future__ import annotations

from collections.abc import Iterable


def is_valid_ordering(p: int, subset: Iterable[int], ordering: list[int]) -> bool:
    """Return True iff `ordering` is a valid ordering of `subset` in ZMod p."""
    if p < 2:
        return False

    target = {int(x) % p for x in subset}
    if 0 in target:
        return False

    if len(ordering) != len(target):
        return False

    norm_ord = [int(x) % p for x in ordering]
    if len(set(norm_ord)) != len(norm_ord) or set(norm_ord) != target:
        return False

    seen_sums: set[int] = set()
    acc = 0
    for x in norm_ord:
        acc = (acc + x) % p
        if acc in seen_sums:
            return False
        seen_sums.add(acc)
    return True
