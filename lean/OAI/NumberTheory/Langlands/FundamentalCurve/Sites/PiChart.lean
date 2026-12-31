module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-!
# Finite powers in module presheaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite



universe u v
variable {C : Type*} [Category* C] {R : Type*} [Ring R]

/-- Coordinates presenting P as a power of Q. -/
structure PiChart (P : Cᵒᵖ ⥤ ModuleCat.{u} R) (Q : Cᵒᵖ ⥤ ModuleCat.{v} R) (ι : Type*) where
  e (X : C) : P.obj (op X) ≃ₗ[R] (ι → Q.obj (op X))
  natural {X Y : C} (f : X ⟶ Y) (x) (i) :
    e X (P.map f.op x) i = Q.map f.op (e Y x i)

namespace PiChart

variable {P : Cᵒᵖ ⥤ ModuleCat.{u} R} {Q : Cᵒᵖ ⥤ ModuleCat.{v} R} {ι : Type*}

/-- The same coordinates for global sections. -/
def secEquiv (h : PiChart P Q ι) : Γₘ P ≃ₗ[R] (ι → Γₘ Q) where
  toFun x i :=
    Γₘ.mk (fun X => h.e X (x.app X) i) (fun f => by rw [← h.natural, x.natural])
  invFun y :=
    Γₘ.mk (fun X => (h.e X).symm (fun i => (y i).app X)) (by
      intro X Y f
      apply (h.e X).injective
      ext i
      rw [h.natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact (y i).natural f)
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

end PiChart

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
