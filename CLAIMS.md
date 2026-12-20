# Claims and evidence

| Statement | Scope and evidence |
|---|---|
| Cyclic repetition | [CyclicRigidity.lean](CyclicDegree5/CyclicRigidity.lean) bounds a cyclic witness at odd t ≥ 1 against any interval upper bound at u ≤ 2t. |
| Equality consequences | The numerical lemma assumes subadditivity, unit increments, positivity, strict inequality from t and a repetition bound. The paper supplies these for the extremal function at equality. |
| Two odd lengths | Distinct t and v with 3 ≤ t < v ≤ 2t cannot simultaneously realize the interval maximum cyclically. |
| Strict gaps | The six odd lengths through 15 starting at 5 are unconditional in Lean. The 25 odd lengths through 53 use upper bounds of 9, 11 and 16 at 23, 29 and 50. |
| Variance | Lean proves a polynomial identity at odd p. The paper identifies the moments by affine averaging over a prime field. Python checks 60 seeded samples. |
| Degree and host score | [Degree5Barrier.lean](CyclicDegree5/Degree5Barrier.lean) proves the deletion threshold for duplicate-free lists and verifies nine examples against specific supplied integers. |
| Interval bounds | [The verifier](scripts/verify_cyclic_degree5_oracle.py) with --anchors generates and checks UNSAT proofs for 8, 20, 23, 25, 29, 30, 35, 40, 45, 50, 54 and 60. This establishes upper bounds only, using the encoding argument in the paper. |
