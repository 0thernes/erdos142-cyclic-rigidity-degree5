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
