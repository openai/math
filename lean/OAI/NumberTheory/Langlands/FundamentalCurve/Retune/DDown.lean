module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.TransposeD
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Fold
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.DecMor

/-! Pullback on D-symbol sections. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open Deco HeckeLFunctions Lift
variable (e : Retag k l) {D : Display l} (U : Family D)

abbrev distro {D : Display k} (W : Family D) := decPull (dSheaf k) W

def dFold : Fold (distro (e.family U)) (distro U) where
  cast _ := (transposeD e _).toEquiv
  natural f := transposeD_natural e ((e.family U).hom f)

def dDown : Γₘ (distro U) ≃ₗ[ℝ] Γₘ (distro (e.family U)) where
  toEquiv := Equiv.ofBijective _ (dFold e U).bijective
  map_add' _ _ := Γₘ.ext fun _ => map_add (transposeD e _).symm _ _
  map_smul' _ _ := Γₘ.ext fun _ => map_smul (transposeD e _).symm _ _

lemma dDown_app (x X) :
    transposeD e (U.dec ((e.visit D).obj X)) ((dDown e U x).app X) =
      x.app ((e.visit D).obj X) :=
  (dFold e U).cast_app x X

lemma transposeD_symm_natural {R S : CommAlgCat.{0} k} {d d'} {f : R ⟶ S}
    (h : (e.deco d).Hom (e.deco d') f) (x) :
    (transposeD e d').symm ((e.deco_hom.mp h).dmap x) =
      h.dmap ((transposeD e d).symm x) := by
  apply (transposeD e d').injective
  rw [LinearEquiv.apply_symm_apply, transposeD_natural, LinearEquiv.apply_symm_apply]

lemma dDown_pull {D'} {U' : Family D'} {F} (h : U.Mapping U' F) (x) :
    dDown e U' ((decMor _ h).sections x) =
      (decMor _ (e.family_mapping h)).sections (dDown e U x) :=
  Γₘ.ext fun X => transposeD_symm_natural e ((e.family_mapping h) X) _

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
