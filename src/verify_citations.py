"""Automated identifier lookup against the arXiv API and Crossref DOI API.

Checks that cited arXiv IDs and DOIs resolve to real entries with non-empty titles
(and `/abs/` URLs for arXiv). Does not verify cited authorship, mathematical claims,
or attribution, which must be reviewed separately.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass
from pathlib import Path

import requests

ARXIV_PATTERN = re.compile(r"\barXiv:(\d{4}\.\d{4,5}(?:v\d+)?)\b", re.IGNORECASE)
DOI_PATTERN = re.compile(r"\b(10\.\d{4,9}/[-._;()/:A-Za-z0-9]+)\b")


@dataclass
class CitationCheck:
    kind: str  # "arxiv" or "doi"
    identifier: str
    exists: bool
    title: str = ""
    error: str = ""

    def to_dict(self) -> dict:
        return asdict(self)


def extract_citations(md_text: str) -> tuple[list[str], list[str]]:
    """Extract unique arXiv IDs and DOIs from Markdown text."""
    arxiv_ids = sorted({m.group(1) for m in ARXIV_PATTERN.finditer(md_text)})
    dois: set[str] = set()
    for m in DOI_PATTERN.finditer(md_text):
        cleaned = m.group(1).rstrip(".,);:]")
        dois.add(cleaned)
    return arxiv_ids, sorted(dois)


def verify_arxiv_id(arxiv_id: str, timeout: int = 15) -> CitationCheck:
    """Verify an arXiv ID exists via the official export.arxiv.org API."""
    url = f"https://export.arxiv.org/api/query?id_list={arxiv_id}"
    try:
        resp = requests.get(
            url,
            timeout=timeout,
            headers={"User-Agent": "erdos-uma-lab/0.1 (jose-ponce-1)"},
        )
        if resp.status_code != 200:
            return CitationCheck("arxiv", arxiv_id, False, error=f"HTTP {resp.status_code}")

        root = ET.fromstring(resp.text)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        entries = root.findall("atom:entry", ns)
        if not entries:
            return CitationCheck("arxiv", arxiv_id, False, error="No entry returned")

        entry = entries[0]
        title_el = entry.find("atom:title", ns)
        id_el = entry.find("atom:id", ns)
        summary_el = entry.find("atom:summary", ns)

        title = " ".join((title_el.text or "").split()) if title_el is not None else ""
        entry_id = (id_el.text or "").strip() if id_el is not None else ""
        summary = (summary_el.text or "").strip() if summary_el is not None else ""

        if title.lower() == "error" or "incorrect id format" in summary.lower():
            return CitationCheck("arxiv", arxiv_id, False, error=summary or "arXiv API error")

        # arXiv returns a real entry URL containing /abs/<id> when found
        if "/abs/" not in entry_id or not title:
            return CitationCheck("arxiv", arxiv_id, False, error="Entry missing /abs/ id or title")

        return CitationCheck("arxiv", arxiv_id, True, title=title)
    except Exception as exc:  # noqa: BLE001
        return CitationCheck("arxiv", arxiv_id, False, error=str(exc))


def verify_doi(doi: str, timeout: int = 15) -> CitationCheck:
    """Verify a DOI exists via the public Crossref REST API."""
    url = f"https://api.crossref.org/works/{doi}"
    try:
        resp = requests.get(
            url,
            timeout=timeout,
            headers={"User-Agent": "erdos-uma-lab/0.1 (mailto:jose-ponce-1@users.noreply.github.com)"},
        )
        if resp.status_code != 200:
            return CitationCheck("doi", doi, False, error=f"HTTP {resp.status_code}")
        data = resp.json()
        titles = data.get("message", {}).get("title", [])
        title = titles[0] if titles else ""
        return CitationCheck("doi", doi, True, title=title)
    except Exception as exc:  # noqa: BLE001
        return CitationCheck("doi", doi, False, error=str(exc))


def scan_markdown_citations(md_text: str) -> list[CitationCheck]:
    """Extract and verify all arXiv IDs and DOIs found in Markdown text."""
    arxiv_ids, dois = extract_citations(md_text)
    results: list[CitationCheck] = []
    for aid in arxiv_ids:
        results.append(verify_arxiv_id(aid))
    for doi in dois:
        results.append(verify_doi(doi))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify arXiv & DOI citations in a Markdown file.")
    parser.add_argument("markdown_file", type=Path)
    args = parser.parse_args()

    text = args.markdown_file.read_text(encoding="utf-8")
    checks = scan_markdown_citations(text)
    payload = [c.to_dict() for c in checks]
    print(json.dumps(payload, indent=2, ensure_ascii=False))
    all_ok = all(c.exists for c in checks)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
