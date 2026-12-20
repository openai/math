module
public import OAI.NumberTheory.RankCircuits.NSA.Internal
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Internal equivalences and permutations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

/-- Internal equivalences -/
@[internal] def HEquiv (A : Obj.{u}) (B : Obj.{v}) : Obj := ★(A ≃ B)

/-- Internal permutations -/
abbrev HPerm (A : Obj.{u}) : Obj := HEquiv A A

variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}

@[internal] def HEquiv.eval (f : HEquiv A B) (x : A) : B := ★(f x)

instance : CoeFun (HEquiv A B) (fun _ => A → B) := ⟨HEquiv.eval⟩

@[internal] def hsymm (f : HEquiv A B) : HEquiv B A := ★(f.symm)
@[internal] def hetrans (f : HEquiv A B) (g : HEquiv B C) : HEquiv A C := ★(f.trans g)

@[simp] theorem hsymm_symm (f : HEquiv A B) : hsymm (hsymm f) = f := by standardize; rfl

@[simp] theorem hsymm_apply_apply (f : HEquiv A B) (x : A) : hsymm f (f x) = x := by
  standardize; simp

@[simp] theorem happly_symm_apply (f : HEquiv A B) (y : B) : f (hsymm f y) = y := by
  standardize; simp

@[simp] theorem hetrans_apply (f : HEquiv A B) (g : HEquiv B C) (x : A) :
    hetrans f g x = g (f x) := by standardize; rfl

def HEquiv.equiv (f : HEquiv A B) : A ≃ B where
  toFun := f
  invFun := hsymm f
  left_inv := hsymm_apply_apply f
  right_inv := happly_symm_apply f

theorem HEquiv.ext {f g : HEquiv A B} : (∀ x, f x = g x) → f = g := by
  standardize; exact Equiv.ext

instance : One (HPerm A) := ⟨★(Equiv.refl A)⟩
instance : Mul (HPerm A) := ⟨fun f g => hetrans g f⟩
instance : Inv (HPerm A) := ⟨hsymm⟩

/-- Note: group powers not defined for transfer. -/
instance : Group (HPerm A) where
  one_mul := by standardize; intro; rfl
  mul_one := by standardize; intro; rfl
  mul_assoc := by standardize; intros; rfl
  inv_mul_cancel := by standardize; simp

@[simp] theorem HPerm.one_apply (x : A) : (1 : HPerm A) x = x := by standardize; rfl

@[simp] theorem HPerm.mul_apply (f g : HPerm A) (x : A) :
    (f * g) x = f (g x) := hetrans_apply ..

@[simp] theorem HPerm.apply_inv_self (f : HPerm A) (x : A) :
    f (f⁻¹ x) = x := happly_symm_apply ..

@[simp] theorem HPerm.inv_apply_self (f : HPerm A) (x : A) :
    f⁻¹ (f x) = x := hsymm_apply_apply ..

theorem HPerm.hsymm_eq_inv (f : HPerm A) : hsymm f = f⁻¹ := rfl

instance [a : HFinite A] [b : HFinite B] : HFinite (HEquiv A B) := by
  standardize with a b
  infer_instance

end OAI.NumberTheory.RankCircuits.NSA
