# Independent Replication Protocol — `CyclicDegree5`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true CyclicDegree5/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh CyclicDegree5
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (13/14 theorems use ZERO Classical.choice; 2 with [] zero axioms; 14/14 theorems)`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_cyclic_degree5_oracle.py
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!MANIFEST.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u MANIFEST.sha256 -
```

The comparison includes every tracked file except `MANIFEST.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance. The earlier `CHECKSUMS.sha256` and the timestamp response retain their original scope. The current inventory does not extend that timestamp.
