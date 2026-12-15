# Odd-Length Cyclic 3-AP Rigidity & Exact Degree-5 Barrier

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-cyclic-rigidity-degree5](https://github.com/0thernes/erdos142-cyclic-rigidity-degree5)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #22 and #30 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true CyclicDegree5/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CyclicDegree5
```

Verbatim `#print axioms` output (`CyclicDegree5/VerifyAxioms.lean`):
```text
'CyclicDegree5.cyclic_window_isInterval3APFree' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.cyclic_repetition_inequality' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.cyclic_equality_consequences' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.no_doubling_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'CyclicDegree5.prime_half_window_variance_identity' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.r3_8_le_4' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.unconditional_strict_cyclic_gap_5_to_15' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.repetition_cert_strict_5_to_53' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.degree_threshold_le_5' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.degree_threshold_ge_6' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.degree5_6_exact_constants' does not depend on any axioms
'CyclicDegree5.count3AP_delete_eq' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.degree5_maximizer_barrier' depends on axioms: [propext, Quot.sound]
'CyclicDegree5.certified_degree5_excess_N20_to_N60' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `CyclicDegree5.lean` and `CyclicDegree5/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_cyclic_rigidity_degree5.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
