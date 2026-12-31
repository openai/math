module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Optimize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Truncation by full asymptotic rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

section
variable {R : Arith} (A : R.Bundle) (X : Sb A.obj)

/-- Bundle of a subobject. -/
abbrev piece : R.Bundle := .of X.obj

private def loss := R.rk A.obj - R.rk X.obj

private def rise := A.sat (A.fiber X)

private lemma rise_rk : R.rk (rise A X).obj = R.rk X.obj := by
  rw [rise, ← A.rank_fiber, (A.rational_fiber X).fiber_sat, A.rank_fiber]

private lemma rise_deg : R.deg X.obj ≤ R.deg (rise A X).obj :=
  EReal.coe_le_coe_iff.mp ((A.deg_le_d_fiber X).trans_eq (A.rational_fiber X).d_eq)

private lemma nonneg : 0 ≤ loss A X := by
  rw [loss, ← A.rank_eq_rk, sub_nonneg]
  exact (piece A X).rank_le_of_monic A X.incl_monic

private lemma top : loss A ⊤ = 0 := by
  rw [loss, sub_eq_zero]
  let x := (⊤ : Sb A.obj)
  exact R.rk_iso ((Mor.IsIso.aid _).monic.iso x.incl_monic
    (by rw [x.range_incl]; simp [x]))

variable [R.Coherent]

private lemma dNeg {ε t : ℝ}
    (h : ∀ y : Sb A.obj,
      R.deg y.obj - t * (loss A y - loss A X) ≤ R.deg X.obj + ε) :
    (piece A (rise A X)).dNeg (-t) ≤ ε := by
  rw [Bundle.dNeg, sub_le_iff_le_add]
  show _ ≤ ε + (R.deg (rise A X).obj - _ * R.rk (rise A X).obj)
  rw [rise_rk]
  apply (Bundle.dPlus_monic _ A (rise A X).incl_monic _).trans
  apply A.dPlus_le_of_monic
  intro W f hf
  let e := f.range.incl_monic.iso hf f.range.range_incl
  rw [← R.deg_iso e, ← R.rk_iso e]
  specialize h f.range
  unfold loss at h
  linarith only [h,rise_deg A X]

end

variable {I : Type} (U : UFrame I) [U.CI]
  {R : I → Arith} [∀ i, (R i).Coherent] (A : ∀ i, (R i).Bundle)

theorem truncate_seq
    (hr : ∃ c, ∀ᶠ i in U.f, (A i).rank ≤ c)
    (hd : ∃ c, ∀ᶠ i in U.f, c ≤ (A i).deg)
    (hn : ∀ i, (A i).dPlus 0 ≤ 0) :
    ∃ p : ∀ i, Sb (A i).obj,
      (∀ i, IsBundle (p i).quot) ∧
      UI U (fun i => piece (A i) (p i)) ∧
      Tendsto (fun i => (R i).rk (A i).obj - (R i).rk (p i).obj) U.f (𝓝 0) := by
  obtain ⟨p,hp,h⟩ := optimize U (fun i => loss (A i))
    (fun i x => (R i).deg x.obj) (fun i => nonneg (A i))
    (fun i x => by simpa using ((A i).sb_le_dPlus 0 x).trans (hn i)) (by
      obtain ⟨c,hc⟩ := hd
      exact ⟨c, hc.mono fun i hi => ⟨⊤, top (A i),
        hi.trans_eq ((R i).deg_top _).symm⟩⟩)
  refine ⟨fun i => rise (A i) (p i),
    fun i => ((A i).rational_fiber _).isSat.2,
    ui_iff_deviation.mpr ⟨?_,?_,?_⟩, ?_⟩
  · obtain ⟨c,hc⟩ := hr
    exact ⟨c, hc.mono fun i hi => le_trans
      (Bundle.rank_le_of_monic _ _ (rise (A i) (p i)).incl_monic) hi⟩
  · intro ε he
    exact ⟨0, Eventually.of_forall fun i =>
      le_trans (Bundle.dPlus_monic _ (A i) (rise (A i) (p i)).incl_monic _)
        ((hn i).trans he.le)⟩
  · intro ε he
    obtain ⟨t,ht⟩ := h ε he
    exact ⟨-t, ht.mono fun _ => dNeg _ _⟩
  · simpa only [rise_rk, loss] using hp

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation
