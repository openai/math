module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Quote
public import OAI.NumberTheory.ShaFiniteness.FS.Tilt

/-!
# Depth gain on images
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle.Quote

open Filter

lemma gain {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A B : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    (h : A.Quote X c e) {f} (hf : A.Integral B f)
    (F : Finset V) (d : V → ℝ)
    (hg : ∀ v ∈ F, (A.hot B f v).Sends (A.base v) ((B.base v).down (d v))) :
    B.Quote (f.map X) (c + ∑ v ∈ F, wt v * d v) e := by
  classical
  let L : B.Bases := fun v => if v ∈ F then (B.base v).down (d v) else B.base v
  have hL : ∀ᶠ v in cofinite, L v = B.base v := by
    filter_upwards [show ∀ᶠ v in cofinite, v ∉ F by simp] with v hv using ite_eq_right hv
  refine (h.map (hf.modify_right L hL ?_)).restore F (fun v hv => ite_eq_right hv)
    d (fun v hv => by rw [show L v = _ from ite_eq_left hv])
  intro v
  unfold L
  split
  · exact hg v ‹_›
  · exact (hf.specialize v).sends

open OAI.NumberTheory.RankCircuits

lemma gain_primes {D : Script} {W : WC D.wt} [W.Sound]
    {A B : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    (h : A.Quote X c e) {f} (hf : A.Integral B f)
    (F : Finset Nat.Primes) (d : Nat.Primes → ℝ)
    (hg : ∀ v : FinPlace D.K, v.1 ∈ F →
      (A.hot B f v).Sends (A.base v) ((B.base v).down (d v.1))) :
    B.Quote (f.map X) (c + ∑ q ∈ F, d q) e := by
  classical
  have hs : ∑ q ∈ F, d q = ∑ v ∈ F.biUnion D.fiber, D.wt v * d v.1 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have he : d q = ∑ v ∈ D.fiber q, D.wt v * d q := by
        rw [← Finset.sum_mul,D.sum_fiber_wt,one_mul]
      exact he.trans (Finset.sum_congr rfl fun v hv => by rw [(D.mem_fiber _ _).mp hv])
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr (fun v hi hj => hij ?_)
      rw [← (D.mem_fiber _ _).mp hi, ← (D.mem_fiber _ _).mp hj]
  rw [hs]
  exact h.gain hf _ (fun v => d v.1) (fun v hv => hg v (by simpa using hv))

end OAI.NumberTheory.ShaFiniteness.WC.Bundle.Quote
