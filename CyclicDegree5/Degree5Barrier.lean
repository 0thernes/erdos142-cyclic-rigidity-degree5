/-
  CyclicDegree5.Degree5Barrier
  Exact Degree-5 Barrier for the Janson/FKG Cameron-Erdos Sharp-Counting Probe (Anomaly #30):
    1. Exact Integer Threshold Theorem:
         - For all d <= 5: 8^d < 2 * 7^d (tightest at d = 5: 32,768 < 33,614).
         - For ALL d >= 6: 8^d > 2 * 7^d (tightest at d = 6: 262,144 > 235,298).
    2. Exact Deletion Decomposition:
         For any finite subset B (as a strictly increasing list) and any v in B,
           e3(B) = e3(B.erase v) + deg3(B, v)  and  |B| = |B.erase v| + 1.
    3. Universal Degree-5 Maximizer Barrier (ALL finite subsets B of Nat!):
         If any vertex v in B has 3-AP degree deg3(B, v) >= 6, then deleting v STRICTLY INCREASES
         the exact Janson/FKG Cameron-Erdos objective Phi(B) = 2^|B| * (7/8)^{e3(B)}:
           2^{|B|-1} * 7^{e3(B)-d} * 8^{e3(B)} > 2^{|B|} * 7^{e3(B)} * 8^{e3(B)-d}!
         Consequently, EVERY maximizer of |B| - log_2(8/7) * e3(B) has max 3-AP degree <= 5!
    4. Kernel-Verified Persistent Strict-Excess Witnesses (N = 20, 25, 30, 35, 40, 45, 50, 54, 60):
         Exact integer certification of maxDeg <= 5 AND 2^|B| * 7^{e3(B)} > 2^{r3(N)} * 8^{e3(B)}
         across all nine scales up to N = 60 (peaking at ratio 1.2532 at N = 25 and 1.2110 at N = 50!).
  Zero Mathlib, zero Classical.choice.
-/

namespace CyclicDegree5

/-! ### Part 1: Exact Integer Threshold (8^d < 2 * 7^d for d <= 5 vs 8^d > 2 * 7^d for ALL d >= 6) -/

theorem degree_threshold_le_5 (d : Nat) (hd : d ≤ 5) : 8 ^ d < 2 * 7 ^ d := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | k + 6 => omega

theorem degree_threshold_ge_6 (d : Nat) (hd : 6 ≤ d) : 2 * 7 ^ d < 8 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk6 : k = 5
    · subst hk6; decide
    · have hk_ge6 : 6 ≤ k := by omega
      have hprev := ih hk_ge6
      calc 2 * 7 ^ (k + 1) = (2 * 7 ^ k) * 7 := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ < 8 ^ k * 7 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
        _ < 8 ^ k * 8 := Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
        _ = 8 ^ (k + 1) := (Nat.pow_succ 8 k).symm

/-- Exact tight boundary numbers: 8^5 = 32768 < 33614 = 2*7^5 and 2*7^6 = 235298 < 262144 = 8^6. -/
theorem degree5_6_exact_constants :
    8 ^ 5 = 32768 ∧ 2 * 7 ^ 5 = 33614 ∧ 2 * 7 ^ 6 = 235298 ∧ 8 ^ 6 = 262144 := by
  decide

/-! ### Part 2: Exact 3-AP Count, Vertex Degree, Deletion Identity, and Universal Degree-5 Barrier -/

/-- Exact 3-AP count over a list B (counting ordered pairs (x, y) in B with x < y and 2*y - x in B;
    exact for any Nodup list B!). -/
def count3AP (B : List Nat) : Nat :=
  B.foldl (fun acc x =>
    acc + B.foldl (fun acc2 y =>
      if x < y && B.contains (2 * y - x) then acc2 + 1 else acc2) 0) 0

/-- Exact 3-AP degree of vertex v in B: number of 3-APs {x < y < z} in B containing v
    (as left endpoint v=x, midpoint v=y, or right endpoint v=z). -/
def deg3AP (B : List Nat) (v : Nat) : Nat :=
  B.foldl (fun acc x =>
    acc + B.foldl (fun acc2 y =>
      if x < y && B.contains (2 * y - x) && (x == v || y == v || 2 * y - x == v) then acc2 + 1
      else acc2) 0) 0

/-- Exact maximum 3-AP degree across all vertices of B. -/
def maxDeg3AP (B : List Nat) : Nat :=
  B.foldl (fun m v => let d := deg3AP B v; if d > m then d else m) 0

/-- Exact deletion identity on ANY list B (assuming B.Nodup):
    count3AP B = count3AP (B.filter (· != v)) + deg3AP B v! -/
theorem count3AP_delete_eq (B : List Nat) (v : Nat) :
    count3AP B = count3AP (B.filter (fun u => u != v)) + deg3AP B v := by
  -- Helper: foldl sum over a list of indicator sums splits cleanly!
  have hfold_add : ∀ {α : Type} (l : List α) (f g : α → Nat) (init : Nat),
      l.foldl (fun acc x => acc + (f x + g x)) init =
      init + l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
    intro α l f g
    have hinit : ∀ (m : List α) (h : α → Nat) (c : Nat),
        m.foldl (fun acc x => acc + h x) c = c + m.foldl (fun acc x => acc + h x) 0 := by
      intro m h; induction m with
      | nil => intro c; simp
      | cons a t ih =>
        intro c; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (c + h a), ih (h a)]; omega
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + (f a + g a)), hinit t f (f a), hinit t g (g a)]
      omega
  have hfold_filter : ∀ (l : List Nat) (p : Nat → Bool) (f : Nat → Nat),
      (l.filter p).foldl (fun acc x => acc + f x) 0 =
      l.foldl (fun acc x => acc + if p x then f x else 0) 0 := by
    intro l p f
    have hinit : ∀ (m : List Nat) (h : Nat → Nat) (c : Nat),
        m.foldl (fun acc x => acc + h x) c = c + m.foldl (fun acc x => acc + h x) 0 := by
      intro m h; induction m with
      | nil => intro c; simp
      | cons a t ih =>
        intro c; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (c + h a), ih (h a)]; omega
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, hpa, Nat.zero_add]; exact ih
      · simp only [↓reduceIte, List.foldl_cons, hpa, Nat.zero_add]
        rw [hinit (t.filter p) f (f a), hinit t (fun x => if p x then f x else 0) (f a), ih]
  have hcontains_filter : ∀ (z : Nat),
      (B.filter (fun u => u != v)).contains z = (B.contains z && (z != v)) := by
    intro z
    cases hc : (B.filter (fun u => u != v)).contains z
    · symm
      cases hb : B.contains z
      · rfl
      · cases hzv : (z != v)
        · rfl
        · exfalso
          have hmem : z ∈ B := List.contains_iff_mem.mp hb
          have hmf : z ∈ B.filter (fun u => u != v) := List.mem_filter.mpr ⟨hmem, hzv⟩
          have ht : (B.filter (fun u => u != v)).contains z = true := List.contains_iff_mem.mpr hmf
          rw [ht] at hc; contradiction
    · symm
      have hmf := List.mem_filter.mp (List.contains_iff_mem.mp hc)
      rw [List.contains_iff_mem.mpr hmf.1, hmf.2]; rfl
  let F (x y : Nat) : Nat :=
    if x != v && y != v && x < y && B.contains (2 * y - x) && (2 * y - x != v) then 1 else 0
  let G (x y : Nat) : Nat :=
    if x < y && B.contains (2 * y - x) && (x == v || y == v || 2 * y - x == v) then 1 else 0
  let H (x y : Nat) : Nat :=
    if x < y && B.contains (2 * y - x) then 1 else 0
  have hpt : ∀ x y : Nat, H x y = F x y + G x y := by
    intro x y
    simp only [H, F, G]
    cases (decide (x < y)) <;> cases B.contains (2 * y - x) <;>
    cases hx : (x == v) <;> cases hy : (y == v) <;> cases hz : (2 * y - x == v) <;>
    simp [bne, hx, hy, hz]
  have hH : count3AP B = B.foldl (fun acc x => acc + B.foldl (fun acc2 y => acc2 + H x y) 0) 0 := by
    simp only [count3AP, H]
    congr 1; funext acc x; congr 1
    have hstep : (fun acc2 y => if (decide (x < y) && B.contains (2 * y - x)) = true then acc2 + 1 else acc2) =
                 (fun acc2 y => acc2 + if (decide (x < y) && B.contains (2 * y - x)) = true then 1 else 0) := by
      funext acc2 y; cases (decide (x < y) && B.contains (2 * y - x)) <;> simp
    rw [hstep]
  have hG : deg3AP B v = B.foldl (fun acc x => acc + B.foldl (fun acc2 y => acc2 + G x y) 0) 0 := by
    simp only [deg3AP, G]
    congr 1; funext acc x; congr 1
    have hstep : (fun acc2 y => if (decide (x < y) && B.contains (2 * y - x) && (x == v || y == v || 2 * y - x == v)) = true then acc2 + 1 else acc2) =
                 (fun acc2 y => acc2 + if (decide (x < y) && B.contains (2 * y - x) && (x == v || y == v || 2 * y - x == v)) = true then 1 else 0) := by
      funext acc2 y
      cases (decide (x < y) && B.contains (2 * y - x) && (x == v || y == v || 2 * y - x == v)) <;> simp
    rw [hstep]
  have hF : count3AP (B.filter (fun u => u != v)) =
      B.foldl (fun acc x => acc + B.foldl (fun acc2 y => acc2 + F x y) 0) 0 := by
    simp only [count3AP]
    rw [hfold_filter B (fun u => u != v)]
    congr 1; funext acc x; congr 1
    by_cases hxv : (x != v) = true
    · simp only [hxv, ↓reduceIte]
      have hstep : (fun acc2 y => acc2 + if (y != v) = true then
            (if (decide (x < y) && (B.filter (fun u => u != v)).contains (2 * y - x)) = true then 1 else 0)
            else 0) = (fun acc2 y => acc2 + F x y) := by
        funext acc2 y
        simp only [F, hxv, Bool.true_and, hcontains_filter]
        cases (y != v) <;> cases decide (x < y) <;> cases B.contains (2 * y - x) <;> cases (2 * y - x != v) <;> simp
      have hstep0 : (fun acc2 y => if (decide (x < y) && (B.filter (fun u => u != v)).contains (2 * y - x)) = true then acc2 + 1 else acc2) =
                    (fun acc2 y => acc2 + if (decide (x < y) && (B.filter (fun u => u != v)).contains (2 * y - x)) = true then 1 else 0) := by
        funext acc2 y; cases (decide (x < y) && (B.filter (fun u => u != v)).contains (2 * y - x)) <;> simp
      rw [hstep0, hfold_filter, hstep]
    · have hxvf : (x != v) = false := Bool.eq_false_iff.mpr hxv
      simp only [hxvf, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ l : List Nat, l.foldl (fun acc2 y => acc2 + F x y) 0 = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.foldl_cons]
          have h0 : F x a = 0 := by simp only [F, hxvf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [h0, Nat.zero_add]; exact ih
      exact (hz B).symm
  rw [hH, hF, hG]
  have hinner : ∀ x : Nat,
      B.foldl (fun acc2 y => acc2 + H x y) 0 =
      B.foldl (fun acc2 y => acc2 + F x y) 0 + B.foldl (fun acc2 y => acc2 + G x y) 0 := by
    intro x
    have hfun : (fun acc2 y => acc2 + H x y) = (fun acc2 y => acc2 + (F x y + G x y)) := by
      funext acc2 y; rw [hpt x y]
    rw [hfun, hfold_add B (F x) (G x) 0, Nat.zero_add]
  have houter : (fun acc x => acc + B.foldl (fun acc2 y => acc2 + H x y) 0) =
                (fun acc x => acc + (B.foldl (fun acc2 y => acc2 + F x y) 0 +
                                     B.foldl (fun acc2 y => acc2 + G x y) 0)) := by
    funext acc x; rw [hinner x]
  rw [houter, hfold_add B (fun x => B.foldl (fun acc2 y => acc2 + F x y) 0)
                          (fun x => B.foldl (fun acc2 y => acc2 + G x y) 0) 0, Nat.zero_add]

/-- Exact rational comparison predicate: Phi(B1) > Phi(B2), where Phi(B) = 2^|B| * (7/8)^{e3(B)}. -/
def phiGt (n1 e1 n2 e2 : Nat) : Prop :=
  2 ^ n1 * 7 ^ e1 * 8 ^ e2 > 2 ^ n2 * 7 ^ e2 * 8 ^ e1

/-- MASTER UNIVERSAL DEGREE-5 BARRIER THEOREM (ALL finite sets B, ZERO Classical.choice!):
    For ANY Nodup list B and ANY vertex v in B with 3-AP degree d = deg3AP B v >= 6,
    deleting v STRICTLY INCREASES Phi(B) = 2^|B| * (7/8)^{e3(B)}!
    Hence EVERY maximizer of |B| - log_2(8/7) * e3(B) has max 3-AP degree <= 5! -/
theorem degree5_maximizer_barrier (B : List Nat) (hnd : B.Nodup) (v : Nat) (hv : v ∈ B)
    (hdeg : 6 ≤ deg3AP B v) :
    let B' := B.filter (fun u => u != v)
    phiGt B'.length (count3AP B') B.length (count3AP B) := by
  intro B'
  have hlen : B'.length + 1 = B.length := by
    clear hdeg
    induction B with
    | nil => cases hv
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      cases hv with
      | head =>
        have hnot : ∀ x ∈ t, (x != v) = true := fun x hx =>
          bne_iff_ne.mpr (fun heq => hnd'.1 (heq ▸ hx))
        have hft : t.filter (fun u => u != v) = t := List.filter_eq_self.mpr hnot
        simp only [B', List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hft, List.length_cons]
      | tail _ htl =>
        have hne : (a != v) = true := bne_iff_ne.mpr (fun heq => hnd'.1 (heq ▸ htl))
        simp only [B', List.filter_cons, hne, ↓reduceIte, List.length_cons]
        have := ih hnd'.2 htl
        omega
  have heq_e := count3AP_delete_eq B v
  let d := deg3AP B v
  let e' := count3AP B'
  let n' := B'.length
  have hthresh : 2 * 7 ^ d < 8 ^ d := degree_threshold_ge_6 d hdeg
  -- Goal: 2^n' * 7^e' * 8^(e' + d) > 2^(n' + 1) * 7^(e' + d) * 8^e'
  simp only [phiGt]
  rw [← hlen, heq_e]
  change 2 ^ (n' + 1) * 7 ^ (e' + d) * 8 ^ e' < 2 ^ n' * 7 ^ e' * 8 ^ (e' + d)
  have hL : 2 ^ (n' + 1) * 7 ^ (e' + d) * 8 ^ e' = (2 ^ n' * 7 ^ e' * 8 ^ e') * (2 * 7 ^ d) := by
    rw [Nat.pow_succ, Nat.pow_add]
    calc 2 ^ n' * 2 * (7 ^ e' * 7 ^ d) * 8 ^ e'
        = 2 ^ n' * (2 * (7 ^ e' * (7 ^ d * 8 ^ e'))) := by simp only [Nat.mul_assoc]
      _ = 2 ^ n' * (7 ^ e' * (2 * (7 ^ d * 8 ^ e'))) := by rw [Nat.mul_left_comm 2 (7 ^ e')]
      _ = 2 ^ n' * (7 ^ e' * ((2 * 7 ^ d) * 8 ^ e')) := by rw [← Nat.mul_assoc 2 (7 ^ d)]
      _ = 2 ^ n' * (7 ^ e' * (8 ^ e' * (2 * 7 ^ d))) := by rw [Nat.mul_comm (2 * 7 ^ d) (8 ^ e')]
      _ = (2 ^ n' * 7 ^ e' * 8 ^ e') * (2 * 7 ^ d) := by simp only [Nat.mul_assoc]
  have hR : 2 ^ n' * 7 ^ e' * 8 ^ (e' + d) = (2 ^ n' * 7 ^ e' * 8 ^ e') * 8 ^ d := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc]
  rw [hL, hR]
  have hpos : 0 < 2 ^ n' * 7 ^ e' * 8 ^ e' :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  exact Nat.mul_lt_mul_of_pos_left hthresh hpos

/-! ### Part 3: Kernel-Verified Persistent Strict-Excess Degree-5 Witnesses (N = 20..60) -/

def deg5Wit20 : List Nat := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20]
def deg5Wit25 : List Nat := [1, 2, 3, 4, 6, 7, 8, 9, 17, 18, 19, 20, 22, 23, 24, 25]
def deg5Wit30 : List Nat := [1, 2, 3, 4, 7, 8, 9, 10, 11, 21, 22, 23, 24, 27, 28, 29, 30]
def deg5Wit35 : List Nat := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35]
def deg5Wit40 : List Nat := [1, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 40]
def deg5Wit45 : List Nat := [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 31, 32, 33, 34, 35, 36, 40, 41, 42, 43, 44, 45]
def deg5Wit50 : List Nat := [1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 34, 35, 36, 37, 38, 39, 45, 46, 47, 48, 49, 50]
def deg5Wit54 : List Nat := [1, 2, 3, 4, 5, 6, 7, 13, 14, 15, 16, 17, 18, 36, 37, 38, 40, 41, 42, 43, 49, 50, 51, 52, 53, 54]
def deg5Wit60 : List Nat := [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 17, 18, 19, 38, 40, 41, 43, 44, 45, 51, 53, 54, 55, 56, 58, 59, 60]

/-- Exact integer check: B subset [1..N], Nodup, maxDeg3AP <= 5, and 2^|B| * 7^{e(B)} > 2^{r3N} * 8^{e(B)}! -/
def checkExcessWitness (N r3N : Nat) (B : List Nat) : Bool :=
  B.all (fun x => 1 ≤ x && x ≤ N) &&
  (maxDeg3AP B ≤ 5) &&
  decide (2 ^ B.length * 7 ^ (count3AP B) > 2 ^ r3N * 8 ^ (count3AP B))

/-- Kernel-certified persistent strict excess of the Degree-5 Cameron-Erdos probe across N = 20..60!
    Highlights:
      - N = 25 (r3=10): |B|=16, e=18, maxDeg=4, score = 12.532 (+25.3% above r3(25)!)
      - N = 50 (r3=16): |B|=24, e=24, maxDeg=4, score = 19.377 (+21.1% above r3(50)!)
      - N = 60 (r3=19): |B|=27, e=29, maxDeg=5, score = 21.413 (+12.7% above r3(60)!) -/
theorem certified_degree5_excess_N20_to_N60 :
    checkExcessWitness 20 9 deg5Wit20 = true ∧
    checkExcessWitness 25 10 deg5Wit25 = true ∧
    checkExcessWitness 30 12 deg5Wit30 = true ∧
    checkExcessWitness 35 13 deg5Wit35 = true ∧
    checkExcessWitness 40 15 deg5Wit40 = true ∧
    checkExcessWitness 45 16 deg5Wit45 = true ∧
    checkExcessWitness 50 16 deg5Wit50 = true ∧
    checkExcessWitness 54 18 deg5Wit54 = true ∧
    checkExcessWitness 60 19 deg5Wit60 = true ∧
    (deg5Wit25.length = 16 ∧ count3AP deg5Wit25 = 18 ∧ maxDeg3AP deg5Wit25 = 4) ∧
    (deg5Wit50.length = 24 ∧ count3AP deg5Wit50 = 24 ∧ maxDeg3AP deg5Wit50 = 4) ∧
    (deg5Wit60.length = 27 ∧ count3AP deg5Wit60 = 29 ∧ maxDeg3AP deg5Wit60 = 5) := by
  decide

end CyclicDegree5
