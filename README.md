# Odd cyclic progressions and the degree-five deletion threshold

Alexander Stephen Donahue · [ORCID](https://orcid.org/0009-0006-8168-9648) · Unrefereed working revision, 20 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Evidence](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limits](LIMITATIONS.md) · [Statement comparison](STATEMENT_FIDELITY.md)

Two odd lengths 3 ≤ t < v ≤ 2t cannot both attain equality between the cyclic and interval three-term progression-free maxima. The strict gap is proved in Lean at odd lengths 5 through 15. Its extension through 53 uses three interval bounds checked separately.

Deleting a vertex of degree at least six strictly improves the stated host score. Nine finite examples beat supplied benchmarks. An independent external computation bounds the interval extremum by each benchmark. The question of arbitrarily large examples remains open.

## Verification

The stronger witness predicate rejects duplicate points. The external mode now requires proof verification for all 12 interval upper bounds, including all nine benchmarks. For Lean 4.35.0, run **lake build** followed by **python3 -I -B -O scripts/verify_proofs.py**. The [workflow](.github/workflows/verify.yml) also checks the full source inventory.

The [archival software citation](CITATION.cff) is for version 1.0.1. That release updated the license while retaining Lake version 1.0.0. For the current manuscript and tests, cite the precise Git commit. Earlier versions under [dist](dist/) and their receipts remain historical.

Code uses [Apache 2.0](LICENSE). See [LICENSE-DOCS](LICENSE-DOCS) for manuscript terms. [Erdős problem 142](https://www.erdosproblems.com/142) remains open.
