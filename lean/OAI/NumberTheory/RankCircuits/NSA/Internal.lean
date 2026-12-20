module
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.RankCircuits.NSA.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-!
# Some common internal types and operations
-/

scoped notation "ℕˢ" => fixed Nat
scoped notation "ℤˢ" => fixed Int

@[internal] def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj := ★(A → B)
scoped infixr:25 " ⟶ᵢ " => Arr

section
variable {A : Obj.{u}} {B : Obj.{v}} {C : Obj.{w}}

@[internal] def ieval (f : A ⟶ᵢ B) (x : A) : B := ★(f x)

instance : CoeFun (A ⟶ᵢ B) (fun _ => A → B) := ⟨ieval⟩

theorem arr_ext {f g : A ⟶ᵢ B} : (∀ x, f x = g x) → f = g := by
  standardize
  exact fun h => funext h

@[internal] def iid (A : Obj) : A ⟶ᵢ A := ★(id)

@[internal] def icomp (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) : A ⟶ᵢ C := ★(g ∘ f)

@[internal] def iconst (A : Obj) (y : B) : A ⟶ᵢ B := ★(fun _ => y)

@[simp] theorem iid_apply (x : A) : iid A x = x := by standardize; rfl

@[simp] theorem icomp_apply (g : B ⟶ᵢ C) (f : A ⟶ᵢ B) (x : A) :
    icomp g f x = g (f x) := by standardize; rfl

@[simp] theorem iconst_apply (y : B) (x : A) : iconst A y x = y := by standardize; rfl

end


@[internal] def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj := ★(A × B)
scoped infixr:35 " ×ᵢ " => ProdObj

section
variable {A : Obj.{u}} {B : Obj.{v}}

@[internal] def ipair (x : A) (y : B) : A ×ᵢ B := ★((x,y))
@[internal] def ifst (z : A ×ᵢ B) : A := ★(z.1)
@[internal] def isnd (z : A ×ᵢ B) : B := ★(z.2)

@[simp] theorem ifst_ipair (x : A) (y : B) : ifst (ipair x y) = x := by standardize; rfl
@[simp] theorem isnd_ipair (x : A) (y : B) : isnd (ipair x y) = y := by standardize; rfl

@[simp] theorem ipair_eta (z : A ×ᵢ B) : ipair (ifst z) (isnd z) = z := by standardize; rfl

def prodEquiv : (A × B) ≃ (A ×ᵢ B) where
  toFun z := ipair z.1 z.2
  invFun z := (ifst z,isnd z)
  left_inv _ := by simp
  right_inv _ := by simp

end

@[internal] def Truth (p : Hy Prop) : Prop := ★(p)

@[simp] theorem truth_std (p : Prop) : Truth (std p) ↔ p := by
  change _ ↔ Transfer.Use p
  standardize
  exact .rfl


theorem truth_ext {p q : Hy Prop} : (Truth p ↔ Truth q) → p=q := by
  standardize
  exact propext

@[simp] theorem std_truth (p : Hy Prop) : std (Truth p) = p :=
  truth_ext (truth_std _)

abbrev IPred (A : Obj) : Obj := A ⟶ᵢ fixed Prop

instance {A : Obj} : Membership A (IPred A) := ⟨fun p x => Truth (p x)⟩

/-- Membership in an internal predicate transfers to function application. -/
theorem ipred_ext {A : Obj} {p q : IPred A} : (∀ x, x ∈ p ↔ x ∈ q) → p=q := by
  standardize
  intro h
  exact funext fun x => propext (h x)

/-- Internal finiteness; as a class via Fact. -/
@[internal] def IsHFinite (A : Obj) : Prop := ★(Finite A)
abbrev HFinite (A : Obj) := Fact (IsHFinite A)

instance (α : Type u) [Finite α] : HFinite (fixed α) := by
  standardize
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ×ᵢ B) := by
  standardize with a b
  infer_instance

instance {A : Obj.{u}} {B : Obj.{v}} [a : HFinite A] [b : HFinite B] : HFinite (A ⟶ᵢ B) := by
  standardize with a b
  infer_instance


@[internal] def hcard (A : Obj) : ℕˢ := ★(Nat.card A)

section
variable {A : Obj}

@[internal] def ISub (p : IPred A) : Obj := ★(Subtype p)

instance [h : HFinite A] (p : IPred A) : HFinite (ISub p) := by
  standardize with h
  infer_instance

variable {p : IPred A}

@[internal] def ival (x : ISub p) : A := ★(x.val)

theorem ival_mem (x : ISub p) : ival x ∈ p := by
  standardize
  exact x.property

theorem ival_inj {x y : ISub p} : ival x = ival y → x = y := by
  standardize
  exact fun h => Subtype.ext h

@[internal] def isub (x : A) (h : x ∈ p) : ISub p := ★(⟨x,h⟩)

@[simp] theorem ival_isub (x : A) (h : x ∈ p) : ival (isub x h) = x := by
  standardize
  rfl

def subEquiv (p : IPred A) : {x : A // x ∈ p} ≃ (ISub p) where
  toFun x := isub _ x.2
  invFun y := ⟨_, ival_mem y⟩
  left_inv _ := Subtype.ext (ival_isub ..)
  right_inv _ := ival_inj (ival_isub ..)

end


@[internal] def HFin (n : ℕˢ) : Obj := ★(Fin n)
@[internal] def hval {n : ℕˢ} (x : HFin n) : ℕˢ := ★(x.val)

instance (n : ℕˢ) : HFinite (HFin n) := by standardize; infer_instance

@[simp] theorem hcard_hFin (n : ℕˢ) : hcard (HFin n) = n := by
  standardize
  simp

section
variable {A : Obj.{u}}

@[internal] def DArr (B : A ⟶ᵢ fixed (Type v)) : Obj := ★(∀ x, B x)

variable {B : A ⟶ᵢ fixed (Type v)}

@[internal] def deval (f : DArr B) (x : A) : B x := ★(f x)

instance : CoeFun (DArr B) (fun _ => ∀ x, B x) := ⟨deval⟩

theorem darr_ext {f g : DArr B} : (∀ x, f x = g x) → f=g := by
  standardize
  exact fun h => funext h

end

instance (α : Type u) [Nonempty α] : Nonempty (Hy α) := by
  standardize
  infer_instance

@[internal] def itransport (A B : Obj) (h : A=B) (x : A) : B := ★(cast h x)

theorem itransport_eq (A B : Obj) (h : A=B) (x : A) :
    itransport A B h x = (h ▸ x : B) := by
  subst B
  change itransport A A rfl x = x
  standardize
  rfl


open Classical in
@[internal] def icond {A : Obj} (p : Hy Prop) (x y : A) : A := ★(if p then x else y)

@[internal_eq] theorem ite_internal {A : Obj} (p : Prop) [Decidable p] (x y : A) :
    (if p then x else y) = icond (truthData p) x y := by
  change _ = icond (std p) x y
  split
  · rename_i h
    standardize
    exact (ite_eq_left h).symm
  · rename_i h
    standardize
    exact (ite_eq_right h).symm

end OAI.NumberTheory.RankCircuits.NSA
