module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Rotors on twins

In return operations for the Schanuel grid proof we use unimodular Gaussian
matrices as rotations on a *twin* register: two packets of wires.
Conventions in this file are always LABEL coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix

namespace Line
variable {n : ℕ}

def actG (z : GaussianInt) : Line n →+ Line n where
  toFun x := ((z.re : Bits n)*x.1 - (z.im : Bits n)*x.2,
    (z.im : Bits n)*x.1 + (z.re : Bits n)*x.2)
  map_zero' := by simp
  map_add' x y := Prod.ext (by dsimp; ring) (by dsimp; ring)

lemma actG_apply (z : GaussianInt) (x : Line n) :
    actG z x = ((z.re : Bits n)*x.1 - (z.im : Bits n)*x.2,
      (z.im : Bits n)*x.1 + (z.re : Bits n)*x.2) := rfl

@[simp] lemma actG_zero (x : Line n) : actG 0 x = 0 := by simp [actG_apply]
@[simp] lemma actG_one (x : Line n) : actG 1 x = x := by simp [actG_apply]

lemma actG_add (z w : GaussianInt) (x : Line n) :
    actG (z+w) x = actG z x + actG w x := by
  apply Prod.ext <;> simp [actG_apply] <;> ring

lemma actG_mul (z w : GaussianInt) (x : Line n) :
    actG (z*w) x = actG z (actG w x) := by
  apply Prod.ext <;> simp [actG_apply] <;> ring

lemma actG_sum {ι : Type*} (s : Finset ι) (z : ι → GaussianInt) (x : Line n) :
    actG (∑ i ∈ s, z i) x = ∑ i ∈ s, actG (z i) x :=
  map_sum (⟨⟨fun z => actG z x, actG_zero x⟩, fun z w => actG_add z w x⟩ :
    GaussianInt →+ Line n) _ _

lemma actG_natCast (k : ℕ) (x : Line n) : actG k x = k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, actG_add, ih, actG_one, succ_nsmul]

lemma actG_map {m : ℕ} (z : GaussianInt) (f : Bits n →+ Bits m) (x : Line n) :
    Prod.map f f (actG z x) = actG z (Prod.map f f x) := by
  simp [actG_apply, ← zsmul_eq_mul]

end Line

namespace ComplexDigits
variable {n : ℕ} {α β δ : Type} [Fintype α]

/-- Action of a Gaussian matrix on labels. -/
def actG (A : Matrix β α GaussianInt) : ComplexDigits n α →+ ComplexDigits n β where
  toFun x i := ∑ j, Line.actG (A i j) (x j)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [Finset.sum_add_distrib]

lemma actG_apply (A : Matrix β α GaussianInt) (x : ComplexDigits n α) (i : β) :
    actG A x i = ∑ j, Line.actG (A i j) (x j) := rfl

lemma actG_add (A B : Matrix β α GaussianInt) (x : ComplexDigits n α) :
    actG (A+B) x = actG A x + actG B x := by
  funext i
  simp only [actG_apply, Matrix.add_apply, Line.actG_add, Finset.sum_add_distrib, Pi.add_apply]

lemma actG_zero (x : ComplexDigits n α) : actG (β := β) 0 x = 0 := by
  funext i
  simp [actG_apply]

lemma actG_mul [Fintype β] (B : Matrix δ β GaussianInt) (A : Matrix β α GaussianInt)
    (x : ComplexDigits n α) : actG (B * A) x = actG B (actG A x) := by
  funext i
  simp only [actG_apply, Matrix.mul_apply, Line.actG_sum, Line.actG_mul, map_sum]
  rw [Finset.sum_comm]

lemma actG_map {m : ℕ} (f : Bits n →+ Bits m) (A : Matrix β α GaussianInt) (x : ComplexDigits n α) :
    (fun i => Prod.map f f (actG A x i)) = actG A (fun i => Prod.map f f (x i)) := by
  funext i
  rw [actG_apply, actG_apply]
  refine (map_sum (f.prodMap f) (fun j => Line.actG (A i j) (x j)) _).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Line.actG_map ..

lemma actG_four {τ : Type} [Fintype β]
    (a : Matrix δ α GaussianInt) (b : Matrix δ β GaussianInt)
    (c : Matrix τ α GaussianInt) (d : Matrix τ β GaussianInt)
    (x : ComplexDigits n α) (y : ComplexDigits n β) :
    actG (fromBlocks a b c d) (Sum.elim x y) =
      Sum.elim (actG a x + actG b y) (actG c x + actG d y) := by
  funext i
  cases i <;> simp [actG_apply, Fintype.sum_sum_type]

variable [DecidableEq α]

lemma actG_scalar (z : GaussianInt) (x : ComplexDigits n α) (i : α) :
    actG (Matrix.scalar α z) x i = Line.actG z (x i) := by
  rw [actG_apply, scalar_apply, Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ h
    rw [diagonal_apply_ne _ h.symm, Line.actG_zero]
  · simp

lemma actG_one (x : ComplexDigits n α) : actG 1 x = x := funext fun i => by
  rw [← map_one (Matrix.scalar α), actG_scalar, Line.actG_one]

def permG (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    GL α GaussianInt →* Equiv.Perm (ComplexDigits n α) where
  toFun g := {
    toFun := actG g.1
    invFun := actG g.2
    left_inv _ := by rw [← actG_mul, g.inv_val, actG_one]
    right_inv _ := by rw [← actG_mul, g.val_inv, actG_one] }
  map_one' := Equiv.ext fun _ => actG_one _
  map_mul' a b := Equiv.ext fun _ => actG_mul a.1 b.1 _

lemma permG_apply (g : GL α GaussianInt) (x : ComplexDigits n α) :
    permG n α g x = actG g.1 x := rfl

end ComplexDigits

namespace Return

/-- Our rotations: 2×2 invertible Gaussian matrices in label coordinates. -/
abbrev GaussianGL := GL (Fin 2) GaussianInt

namespace Twin
variable (α : Type) [Fintype α] [DecidableEq α]
variable {R : Type*} [CommSemiring R]

/-- Two identical packets, with 2×2 matrices operating pointwise. -/
def mat : Matrix (Fin 2) (Fin 2) R →+* Matrix (α ⊕ α) (α ⊕ α) R where
  toFun A := fromBlocks
    (scalar α (A 0 0)) (scalar α (A 0 1))
    (scalar α (A 1 0)) (scalar α (A 1 1))
  map_zero' := by simp
  map_one' := by simp
  map_add' A B := by simp only [Matrix.add_apply, map_add, fromBlocks_add]
  map_mul' A B := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_apply (n := Fin 2), Fin.sum_univ_two, map_add, map_mul]

lemma mat_apply (A : Matrix (Fin 2) (Fin 2) R) : mat α A =
    fromBlocks (scalar α (A 0 0)) (scalar α (A 0 1))
      (scalar α (A 1 0)) (scalar α (A 1 1)) := rfl

def gl : GL (Fin 2) R →* GL (α ⊕ α) R := Units.map (mat α).toMonoidHom

lemma val_gl (g : GL (Fin 2) R) : (gl α g).1 = mat α g.1 := rfl

lemma map_mat {S : Type*} [CommSemiring S] (f : R →+* S) (A : Matrix (Fin 2) (Fin 2) R) :
    (mat α A).map f = mat α (A.map f) := by
  have h (x : R) : (scalar α x).map f = scalar α (f x) := by
    ext i j
    by_cases hij : i = j <;> simp [scalar_apply, hij]
  rw [mat_apply, mat_apply, fromBlocks_map, h, h, h, h]
  rfl

lemma transpose_mat (A : Matrix (Fin 2) (Fin 2) R) :
    (mat α A)ᵀ = mat α Aᵀ := by
  rw [mat_apply, mat_apply, fromBlocks_transpose]
  simp [scalar_apply]

/-- Vertical and horizontal actions commute. -/
lemma mat_interchange {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix α β R) :
    mat α A * fromBlocks B 0 0 B = fromBlocks B 0 0 B * mat β A := by
  have h (z : R) : scalar α z * B = B * scalar β z := by
    ext i j
    rw [scalar_apply, scalar_apply, diagonal_mul, mul_diagonal, mul_comm]
  simp only [mat_apply, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, h]

end Twin

def spin (n : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    GaussianGL →* Equiv.Perm (ComplexDigits n (α ⊕ α)) :=
  (ComplexDigits.permG n (α ⊕ α)).comp (Twin.gl α)

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma spin_apply (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    spin n α g x = ComplexDigits.actG (Twin.mat α g.1) x := rfl

lemma spin_inl (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    spin n α g x (.inl i) =
    Line.actG (g.1 0 0) (x (.inl i)) + Line.actG (g.1 0 1) (x (.inr i)) := by
  have h : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := funext fun j => by cases j <;> rfl
  conv_lhs => rw [h, spin_apply, Twin.mat_apply, ComplexDigits.actG_four]
  rw [Sum.elim_inl, Pi.add_apply, ComplexDigits.actG_scalar, ComplexDigits.actG_scalar]
  rfl

lemma spin_inr (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) (i : α) :
    spin n α g x (.inr i) =
    Line.actG (g.1 1 0) (x (.inl i)) + Line.actG (g.1 1 1) (x (.inr i)) := by
  have h : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := funext fun j => by cases j <;> rfl
  conv_lhs => rw [h, spin_apply, Twin.mat_apply, ComplexDigits.actG_four]
  rw [Sum.elim_inr, Pi.add_apply, ComplexDigits.actG_scalar, ComplexDigits.actG_scalar]
  rfl

lemma spin_precomp {β : Type} [Fintype β] [DecidableEq β]
    (g : GaussianGL) (f : β → α) (x : ComplexDigits n (α ⊕ α)) :
    spin n α g x ∘ Sum.map f f =
      spin n β g (x ∘ Sum.map f f) := by
  funext i
  cases i <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, spin_inl, spin_inr]

lemma spin_map {m : ℕ} (f : Bits n →+ Bits m) (g : GaussianGL) (x : ComplexDigits n (α ⊕ α)) :
    (fun i => Prod.map f f (spin n α g x i)) =
    spin m α g (fun i => Prod.map f f (x i)) := by
  simp only [spin_apply]
  exact ComplexDigits.actG_map ..

end Return
end OAI.NumberTheory.Transcendence.Schanuel
