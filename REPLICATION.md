# Reproduction

Use the pinned Lean 4.35.0 toolchain, Python 3.11 or later and a clean LF checkout. Record the Git commit before building.

~~~sh
git rev-parse HEAD
lake build
lake env lean -DwarningAsError=true CyclicDegree5/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
lake env leanchecker --fresh CyclicDegree5
python3 -I -B -O scripts/verify_proofs.py
~~~

For full external verification, make CaDiCaL and [DRAT-trim](https://github.com/marijnheule/drat-trim) available on PATH. The workflow gives the pinned checker and source digest. Run

~~~sh
python3 -I -B -O scripts/verify_cyclic_degree5_oracle.py --anchors
~~~

Expect twelve checked DRAT proofs. Omitting --anchors runs just the sampled variance and witness checks. A missing solver or checker in external mode is an error. The SAT encoding and the interpretation of its answer remain external to Lean.

From the paper directory, use **tectonic --keep-logs main.tex**. Check the newly built PDF separately from the archived edition.

## Verify the tracked tree

Use a clean Linux checkout of the revision you intend to test. Run these commands from the repository root before rebuilding any artifacts.

```bash
set -euo pipefail
git ls-files -z -- ':!MANIFEST.sha256' | LC_ALL=C sort -z | xargs -0 -r sha256sum -- | diff -u MANIFEST.sha256 -
```

The comparison includes every tracked file except `MANIFEST.sha256` itself. A missing, duplicate, extra or altered entry changes the output. An empty diff and exit code zero mean that the contents agree. Verify the commit independently to establish provenance. The earlier `CHECKSUMS.sha256` and the timestamp response retain their original scope. The current inventory does not extend that timestamp.

## Live dependency and type checks

After **lake build**, run **python3 -I -B -O scripts/verify_proofs.py** with Python 3.11 or later. The [inventory](scripts/proof_inventory.json) lists the core and solution names. Each solution must elaborate in Lean at the complete type extracted from the template, including all quantified hypotheses. The generated example suppresses the unused-binder linter locally. The proof build retains warnings as errors. A separate substitution at type False must fail with a type mismatch.

The parser rejects extra, absent, duplicate or reordered dependency reports and axioms outside the three permitted by the comparator. Seven malformed examples exercise its error handling. This checks the named declarations and solution types. Any mathematical interpretation beyond those types requires separate justification.

The software citation refers to the archived edition. Cite the tested Git revision when using the working corrections. MANIFEST.sha256 inventories the tracked working tree except itself. CHECKSUMS.sha256 and its timestamp retain their historical meaning.
