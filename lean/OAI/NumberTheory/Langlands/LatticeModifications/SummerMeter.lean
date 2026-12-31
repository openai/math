module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Summer
public import OAI.NumberTheory.Langlands.Meter

/-!
# Summer untilt budget
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Clearance ArithmeticShtukas Mountain
variable {F : Type} [Field F] [NumberField F]

lemma FieldSetup.summerGrid_g (S : FieldSetup F) :
    S.summerGrid.g = max 1 ⌈(Price.peak.γ (2*S.clock.totalDim))⁻¹⌉₊ :=
  standardGrid_g _ _

lemma Clearance.TariffCard.le_summerGrid_g
    (t : TariffCard) {S : FieldSetup F} (D : Domain S.clock) :
    (t.meter D).g ≤ (S.summerGrid.g : ℝ) := by
  rw [FieldSetup.summerGrid_g]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

end OAI.NumberTheory.Langlands.LatticeModifications
