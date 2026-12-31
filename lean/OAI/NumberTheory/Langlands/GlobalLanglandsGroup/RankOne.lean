module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Twist
public import OAI.NumberTheory.Langlands.RankOne
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps

/-! Coefficients for rank-one cuspidals. -/

public section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open Langlands.URep.Class

variable [HasCoeff K] [HasPicard K] [TwistCorr K]

lemma coeff_rankOne_char_of_dim (π : UCusp F 1) (hd : (coeff K ι π).dim = 1)
    (z : ZF K ι) :
    (coeff K ι π).char z = π.central (picardGeom K ι z) := by
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (((coeff K ι π).card_roots z).trans hd)
  rw [← TwistCorr.det, ← prod_roots, ← sum_roots, hx,
    Multiset.prod_singleton, Multiset.sum_singleton]

variable [Stabilizers K] [WeakCorr K]

lemma coeff_rankOne (π : UCusp F 1) :
    coeff K ι π = lineUnit (π.central.comp (picardGeom K ι))
      (fun _ ↦ π.central_unitary _) := by
  apply char_injective
  funext z
  erw [char_lineUnit]
  exact coeff_rankOne_char_of_dim K ι π (WeakCorr.dim K ι π) z

lemma coeff_ofChar (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    coeff K ι (UCusp.ofChar χ hχ) = lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _) := by
  apply char_injective
  funext z
  erw [coeff_rankOne, char_lineUnit, char_lineUnit, UCusp.central_ofChar]

lemma coeff_trivial : coeff K ι (UCusp.trivial F) = 1 := by
  apply char_injective
  funext z
  erw [coeff_rankOne, char_lineUnit, char_one, UCusp.central_trivial]
  rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
