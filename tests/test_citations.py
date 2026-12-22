"""Tests for arXiv and Crossref DOI citation verification."""

from __future__ import annotations

from src.verify_citations import (
    extract_citations,
    verify_arxiv_id,
    verify_doi,
)


def test_extract_citations_regex() -> None:
    sample = (
        "See Carr [arXiv:2508.19302] and Erdős-Gyárfás "
        "DOI 10.1016/s0012-365x(98)00323-9. Ignore fake arXiv:9999.99999."
    )
    arxivs, dois = extract_citations(sample)
    assert arxivs == ["2508.19302", "9999.99999"]
    assert dois == ["10.1016/s0012-365x(98)00323-9"]


def test_verify_real_and_bogus_arxiv() -> None:
    real = verify_arxiv_id("2508.19302")
    assert real.exists is True, real.error
    assert len(real.title) > 5

    bogus = verify_arxiv_id("9999.99999")
    assert bogus.exists is False


def test_verify_real_and_bogus_doi() -> None:
    # Erdős & Gyárfás (1999), Split and balanced colorings of complete graphs
    real = verify_doi("10.1016/s0012-365x(98)00323-9")
    assert real.exists is True, real.error

    bogus = verify_doi("10.99999/nonexistent-erdos-fake-2026")
    assert bogus.exists is False
