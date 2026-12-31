module

public import OAI.NumberTheory.Langlands.ParamFamily.Defs
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.PlacesGalois

/-!
# Localizing Artin representations with Hecke twists (P1 §27)
-/

@[expose] public section
noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F : Type} [Field F] [NumberField F]
variable (P : Param (AbsGal F)) (χ : HeckeChar F)

/-- The twisted representation at v, arithmetic convention. -/
def artinLocal (v : Place F) : Param (LocalWeil v.Comp) :=
  P.comp (v.loc.galMap.comp (LocalWeil.toGalois _)) * (χ.localComponent v).toParam.dual

lemma artinLocal_char (v : Place F) (w : LocalWeil v.Comp) :
    (artinLocal P χ v).char w =
      P.char (v.loc.galMap (LocalWeil.toGalois _ w)) *
        χ.localComponent v (LocalWeil.classArith _ w) := by
  simp [artinLocal, LocalWeil.classGeom_apply, -LocalChar.dual_toParam]

lemma dim_artinLocal (v : Place F) : (artinLocal P χ v).dim = P.dim := by
  simp [artinLocal]

/-- The parameter family, converted to geometric convention. -/
def artinFamily : ParamFamily.Actual F where
  dim := P.dim
  finite v := (artinLocal P χ v.toPlace).dual.comp (ContinuousMonoidHom.fst _ _)
  infinite v := (artinLocal P χ v.toPlace).dual

lemma artinFamily_dim : (artinFamily P χ).dim = P.dim := rfl

lemma artinFamily_finite (v) :
    (artinFamily P χ).finite v = (artinLocal P χ v.toPlace).dual.comp
      (ContinuousMonoidHom.fst _ _) := rfl

lemma artinFamily_infinite (v) :
    (artinFamily P χ).infinite v = (artinLocal P χ v.toPlace).dual := rfl

lemma artinFamily_compatibleDim : (artinFamily P χ).CompatibleDim where
  finite v := by rw [artinFamily_finite, Param.dim_comp, Param.dim_dual,
    dim_artinLocal, artinFamily_dim]
  infinite v := by rw [artinFamily_infinite, Param.dim_dual, dim_artinLocal, artinFamily_dim]

end OAI.NumberTheory.Langlands
