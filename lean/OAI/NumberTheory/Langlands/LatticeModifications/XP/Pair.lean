module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-!
# Horizontal coordinate notation

One additional fee coordinate; widths indexed by some finite palette `σ`.
Labels of XP (horizontal paid counter).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Lab

variable {σ A R : Type}

/-- Label `(x,a)`, widths and fee. -/
def duo (x : σ → A) (a : A) : Option σ → A
  | some i => x i
  | none => a

@[simp] theorem duo_some (x : σ → A) (a : A) (i : σ) : duo x a (some i) = x i := rfl

@[simp] theorem duo_none (x : σ → A) (a : A) : duo x a none = a := rfl

@[simp] theorem duo_ext (z : Option σ → A) : duo (z ∘ some) (z none) = z :=
  funext fun i => by cases i <;> rfl

theorem exists_duo (z : Option σ → A) : ∃ x a, z = duo x a :=
  ⟨_, _, (duo_ext z).symm⟩

@[simp] theorem duo_zero [Zero A] : duo (σ := σ) 0 (0 : A) = 0 :=
  funext fun i => by cases i <;> rfl

@[simp] theorem duo_add [Add A] (x y : σ → A) (a b : A) :
    duo x a + duo y b = duo (x + y) (a + b) :=
  funext fun i => by cases i <;> rfl

@[simp] theorem duo_sub [Sub A] (x y : σ → A) (a b : A) :
    duo x a - duo y b = duo (x - y) (a - b) :=
  funext fun i => by cases i <;> rfl

@[simp] theorem duo_neg [Neg A] (x : σ → A) (a : A) :
    -duo x a = duo (-x) (-a) :=
  funext fun i => by cases i <;> rfl

@[simp] theorem duo_smul [SMul R A] (r : R) (x : σ → A) (a : A) :
    r • duo x a = duo (r • x) (r • a) :=
  funext fun i => by cases i <;> rfl

@[simp] theorem qr_duo (x : σ → ℚ) (a) :
    qr (duo x a) = duo (qr x) a :=
  funext fun i => by cases i <;> rfl

@[simp] theorem rc_duo (x : σ → ℝ) (a) :
    rc (duo x a) = duo (rc x) a :=
  funext fun i => by cases i <;> rfl

@[simp] theorem re_duo (x : σ → ℂ) (a) :
    re (duo x a) = duo (re x) a.re :=
  funext fun i => by cases i <;> rfl

@[simp] theorem im_duo (x : σ → ℂ) (a) :
    im (duo x a) = duo (im x) a.im :=
  funext fun i => by cases i <;> rfl

/-- Embedding of width labels. -/
def only (R : Type) [Semiring R] : (σ → R) →ₗ[R] (Option σ → R) where
  toFun x := duo x 0
  map_add' := by simp
  map_smul' := by simp

@[simp] theorem only_apply [Semiring R] (x : σ → R) : only R x = duo x 0 := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.XP
