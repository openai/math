module

public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.MotionRational

/-! Absolute orbits. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

lemma rational_times (x : PlacePt K) (t : ℝ) :
    t ∈ x.rational.times ↔ ∃ z ∈ x.D, z.1.toAdd = t := by
  rw [rational, place_times]
  constructor
  · rintro ⟨z, hz, ht⟩
    exact ⟨ZF.subtype K _ z, hz, ht⟩
  · rintro ⟨z, hz, ht⟩
    exact ⟨(ZF.rational K _).symm z, hz, ht⟩

lemma rational_eq (x y : PlacePt K) :
    x.rational = y.rational ↔ ∃ z : TimeGroup K, z • x = y := by
  rw [rational, rational, place_eq_place]
  exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨z, h⟩ => ⟨(ZF.rational K _).symm z, h⟩⟩

@[simp] lemma rational_smul (x : PlacePt K) (z : TimeGroup K) :
    (z • x).rational = x.rational :=
  ((x.rational_eq _).mpr ⟨z, rfl⟩).symm

lemma rational_abv (x : PlacePt K) (a : ℚ) :
    x.rational.abv a = x.abv (algebraMap ℚ _ a) :=
  x.place_abv (.id _) a _ rfl

end OAI.NumberTheory.Langlands.PlacePt
