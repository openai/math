module

public import OAI.NumberTheory.Langlands.Cue
public import OAI.NumberTheory.Langlands.FlowStep

/-!
# Unary quotient actions

Paper 3 Descent ↔ Kernel. For the field quotient, write the acting group
as a unary power (i.e., via evaluation at 0). These checks identify the actor
in FlowStep with literal shifts (hence with unary deck presentations)
and with Kernel's conventions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.FieldCast

open _root_.CategoryTheory Kernel TimeGroup FundamentalCurve Context

variable {K : Type} [Group K] [TopologicalSpace K] (B : OpenSubgroup K)

/-- Group identification for the unary tag convention. -/
def atLegZero : (Fin 1 → B) ≃* B := (Cue.curve B).index.symm

theorem atLegZero_apply (r) : atLegZero B r = r 0 := rfl

theorem includeField_eq (r) : includeField B r = atZero (atLegZero B r) := rfl

theorem field_shift :
    Permission.untag (field B) =
      ((shiftHom _).comp (incl B).toMonoidHom).comp (includeField B) := by
  apply MonoidHom.ext
  intro r
  apply hom_ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem time_shift :
    Permission.untag (time B) = (shiftHom _).comp (incl B).toMonoidHom := by
  apply MonoidHom.ext
  intro r
  apply hom_ext
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

theorem conjug_center (x : Multiplicative ℝ) :
    Kernel.conjug (B := B) (x,1) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro r
  funext i
  change 1 * r i * 1⁻¹ = r i
  simp

/-- The cues to use in kernel diagram operations. -/
def singleCue : Cue B (Permission.single (TimeGroup K)) (Fin 1 → B) :=
  ⟨curve_rolls _, .refl _⟩

theorem field_cast :
    field B = (singleCue B).action := rfl

variable {B} (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]

theorem compact_cast :
    compact E = (singleCue B).leg E (0 : Fin 1) := rfl

theorem white_cast (Γ : Type) [Group Γ] :
    white Γ = Cue.scalar Γ := rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.FieldCast
