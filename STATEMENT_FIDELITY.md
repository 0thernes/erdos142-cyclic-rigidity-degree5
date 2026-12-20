# Specification and solution types

The [challenge](lean/Challenge.lean) uses deliberately incomplete templates. The [solution](lean/Solution.lean) supplies the actual proofs. The [proof inventory](scripts/proof_inventory.json) names both namespaces explicitly.

The local checker extracts the quantified statement of each template, discards the placeholder, and asks Lean to elaborate the corresponding solution constant at that type. It also checks the [core declaration list](CyclicDegree5/VerifyAxioms.lean) and the solution dependency reports. The comparison covers the enumerated declarations. See [CLAIMS.md](CLAIMS.md) for the additional interpretations and computational inputs in the manuscript.
