module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Pulse.Tip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Cost

/-! Full cost in the fog (used for short objects). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} (g : Fog I)

/-- Full (window) length as accumulated fog cost. -/
def fee : g.world → ℝ≥0∞ :=
  tip g.τ g.ν

variable {X Y Z : g.world}

lemma fee_next (X) : fee g X = g.ν X + fee g (g.depth X).range.obj :=
  tip_next g.τ g.ν X

lemma ν_le_fee (X) : g.ν X ≤ fee g X :=
  tip_ge _ _ _

lemma fee_monic {f : Mor X Y} (h : f.Monic) : fee g X ≤ fee g Y :=
  tip_monic _ _ g.ν_monic h

lemma fee_iso (e : IsoA X Y) : fee g X = fee g Y :=
  tip_iso _ _ g.ν_monic e

lemma fee_zero (h : aid X = 0) : fee g X = 0 :=
  tip_zero _ _ g.ν_monic ((g.ν_eq_zero _).mpr h)

lemma fee_le {n} (hx : Out g.τ n X) : fee g X ≤ n * g.ν X :=
  tip_le _ _ g.ν_monic (fun _ h => (g.ν_eq_zero _).mpr h) hx

lemma fee_killed (h : g.depth X = 0) : fee g X = g.ν X := by
  apply le_antisymm _ (ν_le_fee g X)
  have hx : Out g.τ 1 X := (one _ _).trans h
  simpa using fee_le g hx

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
