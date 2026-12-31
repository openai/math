module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarDefs
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs

/-! Isobar coefficient by additivity. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasCoeff K]

namespace Isobar

def coeff (I : Isobar F) : URep.Class (ZF K ι) :=
  (I.map (fun p ↦ _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι p.cusp)).sum

variable (I J : Isobar F) (p : TotalCusp F)

@[simp] lemma coeff_zero : coeff K ι 0 = 0 := by simp [coeff]

@[simp] lemma coeff_add : coeff K ι (I + J) = I.coeff K ι + J.coeff K ι := by
  simp [coeff]

@[simp] lemma coeff_cons : coeff K ι (p ::ₘ I) = _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι p.cusp + I.coeff K ι := by
  simp [coeff]

@[simp] lemma coeff_singleton : coeff K ι {p} = _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι p.cusp := by
  simp [coeff]

@[simp] lemma coeff_of {n : ℕ} [NeZero n] (π : UCusp F n) :
    coeff K ι (of π) = _root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.coeff K ι π :=
  coeff_singleton _ _ _

end Isobar

/-- Total choice of isobar attached to a representation (characterized under Corr). -/
@[no_expose] def isobar (x : URep.Class (ZF K ι)) : Isobar F :=
  Classical.epsilon (fun I ↦ I.coeff K ι = x)

lemma coeff_isobar_of_exists (x : URep.Class (ZF K ι))
    (h : ∃ I : Isobar F, I.coeff K ι = x) :
    (isobar K ι x).coeff K ι = x :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
