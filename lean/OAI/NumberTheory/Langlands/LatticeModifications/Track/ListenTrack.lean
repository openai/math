module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Interlude
public import OAI.NumberTheory.Langlands.LatticeModifications.Convex
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marginal notes from a track
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set MeasureTheory

namespace Track

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
    {x : ℝ → α} (hx : Track x)

include hx in
lemma path : IsOfferPath x :=
  ⟨isLowerSet_univ, fun t _ _ ha => hx.slide t ha⟩

include hx in
lemma gap_continuous (g : α) : Continuous (fun p => gap (x p) g) :=
  continuousOn_univ.mp ((hx.path.convexOn_gap g).continuousOn isOpen_univ)

def toMelody (hx : Track x) : Melody where
  pitch p := if p ≤ 0 then 0 else derivWithin (fun q => gap (x q) ⊥) (Ioi p) p
  first := fun hp => ite_eq_left hp
  mono := by
    intro p q hpq
    have hc := hx.path.convexOn_gap ⊥
    have hu : q ∈ interior (@univ ℝ) := by simp
    dsimp only
    split_ifs with hp hq hq
    · exact le_rfl
    · refine le_trans ?_ ((hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) hu
          (not_le.mp hq)).trans (hc.leftDeriv_le_rightDeriv_of_mem_interior hu))
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (gap_mono_left (hx.mono (not_le.mp hq).le) _))
        (sub_nonneg.mpr (not_le.mp hq).le)
    · exact (hp (hpq.trans hq)).elim
    · exact hc.monotoneOn_rightDeriv (by simp) hu hpq

lemma tune (p) : hx.toMelody.tune p = gap (x p) ⊥ := by
  rcases le_total p 0 with hp | hp
  · rw [Melody.tune_nonpos _ hp, hx.silence hp, gap_self]
  rw [Melody.tune, intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hx.gap_continuous ⊥).continuousOn _ hx.toMelody.mono.intervalIntegrable,
    hx.silence le_rfl, gap_self, sub_zero]
  intro z hz
  have hz0 : 0 < z := (min_eq_left hp).symm.trans_lt hz.1
  simpa only [toMelody, ite_eq_right hz0.not_ge] using
    (hx.path.convexOn_gap ⊥).hasDerivWithinAt_rightDeriv_of_mem_interior
      (show z ∈ interior (@univ ℝ) by simp)

end Track

end OAI.NumberTheory.Langlands.LatticeModifications
