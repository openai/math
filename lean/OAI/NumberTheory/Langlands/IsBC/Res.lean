module

public import OAI.Algebra.Langlands.Res
public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.Algebra.Category.Ring.Constructions
import OAI.NumberTheory.Langlands.IsBCTensor

public section

namespace OAI.NumberTheory.Langlands

open Algebra.Langlands

open CategoryTheory TensorProduct

variable {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
variable {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module D N]

lemma IsBC.res (sq : IsPushout f g i j)
    {F : M →ₛₗ[i.hom] N} (h : IsBC F) :
    IsBC (Res.map (show i.hom.comp f.hom = j.hom.comp g.hom from congrArg (·.hom) sq.w) F) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := i.hom.toAlgebra
  let := j.hom.toAlgebra
  let := (f ≫ i).hom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C D := .of_algebraMap_eq fun x => congrArg (·.hom x) sq.w
  have : Algebra.IsPushout A C B D := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  let := Module.compHom M f.hom
  let := Module.compHom N j.hom
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower C D N := .of_algebraMap_smul fun _ _ => rfl
  let E := (Algebra.IsPushout.cancelBaseChange A C B D M).symm.trans
    ((IsBC.fromTensor (R := B) (S := D) h).restrictScalars C)
  refine (congrArg IsBC ?_).mp ((IsBC.equiv E).comp (isBC_extendSL A C M))
  refine LinearMap.ext fun x => ?_
  change IsBC.fromTensor (R := B) (S := D) h
    ((Algebra.IsPushout.cancelBaseChange A C B D M).symm (1 ⊗ₜ x)) = F x
  erw [Algebra.IsPushout.cancelBaseChange_symm_tmul, IsBC.fromTensor_tmul,
    map_one, one_smul]

end OAI.NumberTheory.Langlands
