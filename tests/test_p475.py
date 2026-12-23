"""Tests for Erdős Problem #475 verifier and multiplicative-orbit solver."""

from __future__ import annotations

from experiments.p475_fp_orderings.dense_complement_analysis import (
    construct_dense_ordering,
    verify_all_dense_orbits,
    verify_all_ik_triples,
)
from experiments.p475_fp_orderings.orbit_solver import (
    verify_prime_all_orbits,
    verify_prime_size_orbits,
)
from experiments.p475_fp_orderings.verifier import is_valid_ordering


def test_zero_total_sum_allowed_matching_475_lean() -> None:
    # Matches `zero_total_sum_example` in FormalConjectures/ErdosProblems/475.lean
    assert is_valid_ordering(5, {1, 4}, [1, 4]) is True
    # Duplicate prefix sum: [1, 4, 1] invalid (duplicate element)
    assert is_valid_ordering(5, {1, 4}, [1, 4, 1]) is False
    # Zero element forbidden in A
    assert is_valid_ordering(5, {0, 1}, [0, 1]) is False
    # Repeated prefix sum: mod 5, [2, 3, 2] invalid, or {1, 2, 3} with [1, 2, 3]: sums 1, 3, 1 (collision!)
    assert is_valid_ordering(5, {1, 2, 3}, [1, 2, 3]) is False
    # Valid ordering of {1, 2, 3} mod 5: [1, 3, 2] -> sums 1, 4, 1 (collision); [2, 1, 3] -> sums 2, 3, 1 (distinct!)
    assert is_valid_ordering(5, {1, 2, 3}, [2, 1, 3]) is True


def test_orbit_solver_primes_up_to_11() -> None:
    for p in (2, 3, 5, 7, 11):
        rep = verify_prime_all_orbits(p)
        assert rep["all_verified"] is True
        assert rep["total_orbits"] >= 1


def test_orbit_solver_p17_t13_exact_35_orbits() -> None:
    rep = verify_prime_size_orbits(17, 13)
    assert rep["orbit_count"] == 35
    assert rep["all_verified"] is True
    assert rep["counterexamples"] == []


def test_closed_form_dense_construction_edge_and_frontier_cases() -> None:
    # Edge primes p = 2, 3, 5, 7 with p <= |A| + 4
    assert is_valid_ordering(2, set(), construct_dense_ordering(2, set()))
    assert is_valid_ordering(2, {1}, construct_dense_ordering(2, {1}))
    assert is_valid_ordering(3, {1, 2}, construct_dense_ordering(3, {1, 2}))
    # Zero-sum p - 3 case B = {b, -b}
    for p in (5, 7, 11, 13, 17, 19, 23):
        A = set(range(1, p)) - {1, p - 1}
        ord_A = construct_dense_ordering(p, A)
        assert is_valid_ordering(p, A, ord_A)
    # All dense orbits up to p = 31 (|B| in {0, 1, 2, 3})
    rep_orbits = verify_all_dense_orbits(31)
    assert rep_orbits["failures"] == 0
    # Unified parity splice lemma across all (i, k) triples up to p = 47
    rep_ik = verify_all_ik_triples(47)
    assert rep_ik["failures"] == 0
