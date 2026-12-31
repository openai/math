module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.PressureClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.KitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Existence
import OAI.NumberTheory.Langlands.LatticeModifications.Spine

/-! Explicit pressure activation. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open ArithmeticIntersections Arith
open scoped AG.Concrete Concrete

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F}

/-- An excellent Palace's festival is ready for pressure. -/
theorem forPalace [DayKit] (V : Palace S) [V.Excellent] :
    Headlines V.f ∧ Backstage V.f := by
  exact pressure V.headliner

/-- Launch without extra hypotheses. -/
theorem launch (S : FieldSetup F) :
    ∃ d : DayKit, letI := d
      ∃ V : Palace S, V.Excellent ∧ Headlines V.f ∧ Backstage V.f := by
  obtain ⟨d⟩ := dayKit_exists
  refine ⟨d, ?_⟩
  obtain ⟨V,h⟩ := Palace.existence S
  exact ⟨V,h,forPalace V⟩

/-- Also for prescribed base and place tower. -/
theorem launchAt [DayKit] (S : FieldSetup F) (B : Base) [B.Valid] (P : PlaceTower) :
    ∃ V : Palace S,
      V.B = B ∧ V.P = P ∧ V.Excellent ∧ Headlines V.f ∧ Backstage V.f := by
  obtain ⟨V,h₁,h₂,h⟩ := Palace.exists_excellent S B P
  exact ⟨V,h₁,h₂,h,forPalace V⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
