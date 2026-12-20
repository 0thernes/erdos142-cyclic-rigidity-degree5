# Changelog

### Verification update · 20 December 2026

Check the quantified challenge types and reject unexpected dependencies in continuous integration. Keep the last archived release identifiable.

## Working revision · 20 December 2026

The stronger witness predicate rejects duplicate points. The external mode now requires proof verification for all 12 interval upper bounds, including all nine benchmarks. Clarified proof boundaries and added direct checks of the quantified solution types.

## [1.0.1] - 2026-12-15

The release aligned the license text with the standard Apache 2.0 license.
The proofs, computational checks and manuscript are unchanged from version 1.0.0.
The Lake package retains its original version, 1.0.0.

Cite [the archived software](https://doi.org/10.5281/zenodo.25241432) at commit
[`433af354d826`](https://github.com/0thernes/erdos142-cyclic-rigidity-degree5/tree/433af354d82698965afeb5fba374859a5fd623f2).
The archive retains the 1.0.0 labels in `CITATION.cff` and `VERSION`.
The main branch corrects both labels to match the tag and deposit.

## [1.0.0] - 2026-12-15
### Added
- Complete zero-Mathlib Lean 4.35.0 formalization (`CyclicDegree5`) resolving Anomalies #22 and #30 (High-Strangeness Frontier of Erdős Problem #142).
- Multi-kernel verification (`lean`, `leanchecker --fresh`, `leanexport` + `nanoda_bin` Rust kernel) and live negative tamper test.
- Independent non-Lean verification oracle (`python3 scripts/verify_cyclic_degree5_oracle.py`).
- Publication-grade AMS-LaTeX preprint (`paper/main.tex`), frozen PDF (`dist/Donahue_2026_cyclic_rigidity_degree5.pdf`), and clean arXiv tarball (`dist/arxiv_submission.tar.gz`).
- Palomar v0.4 bundle (`lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`) and Build Standard v1.2.0 metadata.
