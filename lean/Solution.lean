/-
  Palomar Benchmark Verified Solution: Pillar 8 (CyclicDegree5)
-/
import CyclicDegree5

namespace CyclicDegree5Solution

theorem challenge_cyclic_repetition_inequality (t u R : Nat) (ht : 1 ≤ t) (hodd : t % 2 = 1)
    (hu : u ≤ 2 * t) (A : Nat → Bool) (hcyc : CyclicDegree5.IsCyclic3APFree A t)
    (hR : ∀ W : Nat → Bool, CyclicDegree5.IsInterval3APFree W u → CyclicDegree5.cardMod W u ≤ R) :
    u * CyclicDegree5.cardMod A t ≤ t * R :=
  CyclicDegree5.cyclic_repetition_inequality t u R ht hodd hu A hcyc hR

theorem challenge_no_doubling_pair (t v rt rv : Nat) (ht : 3 ≤ t) (ht_odd : t % 2 = 1) (hv_odd : v % 2 = 1)
    (htv : t < v) (hv2t : v ≤ 2 * t) (hrt_pos : 1 ≤ rt)
    (At : Nat → Bool) (hAt_cyc : CyclicDegree5.IsCyclic3APFree At t) (hAt_card : CyclicDegree5.cardMod At t = rt)
    (Av : Nat → Bool) (hAv_cyc : CyclicDegree5.IsCyclic3APFree Av v) (hAv_card : CyclicDegree5.cardMod Av v = rv)
    (hRt : ∀ W : Nat → Bool, CyclicDegree5.IsInterval3APFree W t → CyclicDegree5.cardMod W t ≤ rt)
    (hRv : ∀ W : Nat → Bool, CyclicDegree5.IsInterval3APFree W v → CyclicDegree5.cardMod W v ≤ rv) :
    False :=
  CyclicDegree5.no_doubling_pair t v rt rv ht ht_odd hv_odd htv hv2t hrt_pos At hAt_cyc hAt_card Av hAv_cyc hAv_card hRt hRv

theorem challenge_degree5_maximizer_barrier (B : List Nat) (hnd : B.Nodup) (v : Nat) (hv : v ∈ B)
    (hdeg : 6 ≤ CyclicDegree5.deg3AP B v) :
    let B' := B.filter (fun u => u != v)
    CyclicDegree5.phiGt B'.length (CyclicDegree5.count3AP B') B.length (CyclicDegree5.count3AP B) :=
  CyclicDegree5.degree5_maximizer_barrier B hnd v hv hdeg

end CyclicDegree5Solution
