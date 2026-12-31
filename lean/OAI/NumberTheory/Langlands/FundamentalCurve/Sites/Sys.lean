module

public import OAI.NumberTheory.Langlands.Hyper.Unit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Resm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-!
# Bridge from module presheaves to the hypercohomology model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

variable {R : Type} [Field R] {C : Type 1} [SmallCategory C]
  {P Q : Cᵒᵖ ⥤ ModuleCat.{1} R}

abbrev asSys (P : Cᵒᵖ ⥤ ModuleCat.{1} R) : Sys R C where
  obj X := VAt P X
  res := resm P
  res_id := resm_id P
  res_comp := resm_comp_apply P

def asHom (η : P ⟶ Q) : (asSys P).Hom (asSys Q) :=
  Sys.Hom.mk (appm η) (fun f x => resm_appm η f x)

@[simp] lemma asHom_app (η : P ⟶ Q) (X) : (asHom η).app X = appm η X := rfl

def ofSect (x : Γₘ P) : (scalars R C).Hom (asSys P) :=
  Cycle.ofGlobal (V := ((asSys P).single 0)) x.app x.natural
    (fun _ => Sys.homog_single _ _ _) (fun _ => rfl)


lemma ofSect_app (x : Γₘ P) (X) (a) : (ofSect x).app X a = a.down • x.app X := rfl

def asGlobal : Γₘ P ≃ₗ[R] (scalars R C).Hom (asSys P) where
  toFun := ofSect
  map_add' _ _ := Cycle.ext fun _ a => smul_add a.down _ _
  map_smul' r _ := Cycle.ext fun _ a => smul_comm a.down r _
  invFun f := .mk (fun X => f.app X (ULift.up 1)) (fun u => f.natural u _)
  left_inv _ := Γₘ.ext fun _ => one_smul _ _
  right_inv f := Cycle.ext fun X a => (f.app_scalars X a).symm

lemma asGlobal_app (x : Γₘ P) (X) (a) : (asGlobal x).app X a = a.down • x.app X := rfl

lemma asGlobal_symm_app (f : (scalars R C).Hom (asSys P)) (X) :
    (asGlobal.symm f).app X = f.app X (ULift.up 1) := rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
