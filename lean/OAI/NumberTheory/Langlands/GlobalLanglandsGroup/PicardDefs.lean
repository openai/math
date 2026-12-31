module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.AdeleSplit

/-! Basic Picard map API. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Arithmetic Picard map. -/
class HasPicard where
  picard {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    ZF K ι →ₜ* IdeleClass F

variable [HasPicard K]

/-- Arithmetic Picard map. -/
abbrev picard : ZF K ι →ₜ* IdeleClass F :=
  HasPicard.picard ι

/-- Inverse (geometric convention). -/
def picardGeom : ZF K ι →ₜ* IdeleClass F :=
  (picard K ι)⁻¹

lemma picardGeom_apply (z) : picardGeom K ι z = (picard K ι z)⁻¹ := rfl

class Picard : Prop where
  time {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (z : ZF K ι) :
    IdeleClass.time F (picard K ι z) = z.fst
  split {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (t : Multiplicative ℝ) :
    picard K ι (t, 1) = IdeleClass.sectionTime F t
  surjective {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    Function.Surjective (picard K ι)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
