module

public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.MotionMeasure

/-!
# Rational-place compatibility on the tower
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.MeasureTheory

variable [HaveStabilizers] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
variable [(Level.full : T.Level).CompactLaws]

theorem _root_.OAI.NumberTheory.Langlands.PlacePt.rational_eq_label (x : PlacePt T.K) :
    x.rational = Place.ratEquiv.symm x.asCompactPt.label := by
  apply Place.times_injective
  ext t
  rw [x.rational_times, x.asCompactPt.times]
  rfl

theorem Level.CompactPt.label_eq_rational (x : (Level.full : T.Level).CompactPt) :
    x.label = Place.ratEquiv x.asPlacePt.rational := by
  rw [x.asPlacePt.rational_eq_label, Equiv.apply_symm_apply]

variable [SecondCountableTopology T.K]

private theorem compat (x : (Level.full : T.Level).CompactPt) :
    (Level.full : T.Level).compactLaw x.label = placeProb T.K x.asPlacePt.rational := by
  rw [placeProb_rational]
  let μ : Measure (PlacePt T.K) := (Level.full : T.Level).compactLaw x.label
  have : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure ((Level.full : T.Level).compactLaw x.label))
  have : SMulInvariantMeasure T.Z (PlacePt T.K) μ :=
    inferInstanceAs (SMulInvariantMeasure (Level.full : T.Level).Z (Level.full : T.Level).CompactPt
      ((Level.full : T.Level).compactLaw x.label))
  change μ = _
  refine x.asPlacePt.hasPeriod.eq_orbitProb (fun d => d.property) ?_
  exact ((Level.full : T.Level).ae_compactLaw _).mono fun y hy => (x.label_eq y).mp hy.symm

variable (T)
theorem compactLaw_eq_placeProb (v : Option Nat.Primes) :
    (Level.full : T.Level).compactLaw v = placeProb T.K (Place.ratEquiv.symm v) := by
  obtain ⟨x,rfl⟩ := Level.CompactPt.label_surjective (L := (Level.full : T.Level)) v
  simpa only [PlacePt.rational_eq_label] using compat x

theorem placeProb_eq_compactLaw (p : Place ℚ) :
    placeProb T.K p = (Level.full : T.Level).compactLaw (Place.ratEquiv p) := by
  simpa only [Equiv.symm_apply_apply] using
    (compactLaw_eq_placeProb T (Place.ratEquiv p)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
