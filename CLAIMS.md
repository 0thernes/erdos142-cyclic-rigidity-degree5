# Claims Ledger — `CyclicDegree5`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #22 and #30 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Universal Repetition Inequality u * |A| <= t * r_3(u) (all odd t >= 1, all u <= 2t) and 3-way Equality Rigidity (r_3(2t)=2r_3(t), r_3(t-1)=r_3(t), r_3(t+1)=r_3(t)+1) | Lean 4.35.0 kernel (`cyclic_repetition_inequality`, `cyclic_equality_consequences`) | Kernel-proved (zero Classical.choice) |
| C2 | Universal No-Doubling-Pair Theorem: NO two odd lengths 3 <= t < v <= 2t can both satisfy C_3 = r_3 (even when gcd(t,v) > 1) | Lean 4.35.0 kernel (`no_doubling_pair`) | Kernel-proved ([propext, Classical.choice, Quot.sound]) |
| C3 | Pure-kernel r_3(8) <= 4, unconditional strict cyclic gap C_3(t) < r_3(t) for odd t in {5..15}, and anchor-certified strict gap across all 25 odd t in {5..53} | Lean 4.35.0 kernel (`r3_8_le_4`, `unconditional_strict_cyclic_gap_5_to_15`, `repetition_cert_strict_5_to_53`) | Kernel-proved (zero Classical.choice) |
| C4 | Universal prime half-window variance identity 4*Var(X) = (p+1)*alpha*(1-alpha) for all odd primes p >= 3 | Lean 4.35.0 kernel (`prime_half_window_variance_identity`) | Kernel-proved (zero Classical.choice) |
| C5 | Universal Degree-5 Cameron-Erdős Maximizer Barrier: deleting any vertex of 3-AP degree >= 6 strictly increases Phi(B) = 2^|B|*(7/8)^e3(B) for ALL finite sets B | Lean 4.35.0 kernel (`degree_threshold_le_5`, `degree_threshold_ge_6`, `count3AP_delete_eq`, `degree5_maximizer_barrier`) | Kernel-proved (zero Classical.choice) |
| C6 | Kernel-certified persistent degree-<=5 strict excess witnesses across N = 20..60 (+25.3% at N=25, +21.1% at N=50) + CaDiCaL/drat-trim s VERIFIED anchors r_3(8)<=4, r_3(23)<=9, r_3(29)<=11, r_3(50)<=16 | Lean 4.35.0 kernel (`certified_degree5_excess_N20_to_N60` []) + Independent Python/CaDiCaL/drat-trim oracle | Kernel + externally certified |
