module

public import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Height bound for budgeted matrix graphs
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable {A B C A' B' : Wire s}

private lemma graph_bound {P Q : R.Bundle} {f : Mor P.gen Q.gen} {D : R.Twist}
    (hn : P.Neutral) (hb : P.Budget Q f D) (hd : 0 ≤ D) :
    ((P.rank * (-D).deg : ℝ) : EReal) ≤ (P.bip Q).d f.graph := by
  let L := P.twist (-D)
  have hf : L.Integral Q f := by
    rw [← Arith.Bundle.budget_zero]
    have k := hb.move (-D)
    rw [add_neg_cancel] at k
    exact k
  have he : L.Integral P (aid _) := by
    have k := (show P.Budget P (aid _) D from P.integral_twist hd).move (-D)
    rw [← Arith.Bundle.budget_zero]
    rw [add_neg_cancel] at k
    exact k
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb'⟩ := hf
  let g := bip.lift a b
  have hg : L.map (P.bip Q) g = bip.lift (aid _) f := by
    unfold g
    rw [L.map_lift,ha,hb']
    rfl
  have hm : g.Monic := by
    rw [← L.monic_map_iff (P.bip Q),hg]
    exact bip.monic_graph f
  rw [← bip.range_graph f,← hg,← L.fiber_range]
  refine le_trans ?_ ((P.bip Q).deg_le_d_fiber _)
  rw [R.deg_range_of_monic hm]
  have hdeg : R.deg L.obj = P.rank * (-D).deg := by
    change R.deg (P.obj ⊗ₒ _) = _
    rw [R.deg_tensor,show R.deg P.obj = 0 from hn.deg,zero_mul,add_zero,Arith.Bundle.rank_eq_rk]
    rfl
  exact le_of_eq (by rw [hdeg])

include h in
lemma Data.Good.graph_bound_map (A B : Wire s) {M} {m : Divisor s F}
    (hb : Mat.Budget M m) (hm : 0 ≤ m) :
    ((-(d.obj A).rank * m.deg : ℝ) : EReal) ≤
      ((d.obj A).bip (d.obj B)).d (d.map A B M).graph := by
  have k := graph_bound (h.obj_neutral A) (h.budget (A := A) (B := B) hb)
    (h.twistLaw.nonneg hm)
  rwa [← h.twistLaw.neg,h.twistLaw.deg,Divisor.deg_neg,mul_neg,← neg_mul] at k

end OAI.NumberTheory.Langlands.OC
