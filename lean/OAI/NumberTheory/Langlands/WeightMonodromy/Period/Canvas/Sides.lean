module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
public import OAI.NumberTheory.Langlands.BoxBook
import Mathlib.Algebra.Group.Pi.Units

/-!
# Side matrices

Block-diagonal row matrices on Canvas output.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas

open PageMatrix

variable {R I : Type*} [Ring R] (C : Canvas) {b c : Bool}

local notation "sq" => Matrix C.Ax C.Ax R
local notation "incR" => inc (R := R)
local notation "prjR" => prj (R := R)

theorem apart_out (h : b ≠ c) : Apart (C.out b) (C.out c) := by
  intro _ _
  simp [h]

theorem out_ext {x y : Matrix C.Out I R}
    (h : ∀ b, prjR (C.out b) * x = prjR (C.out b) * y) :
    x = y := by
  ext ⟨b, a⟩ i
  specialize h b
  rw [prj_mul, prj_mul] at h
  exact congrArg (fun m => m a i) h

theorem out_lr (b : Bool) {x y : Matrix C.Out I R}
    (h₁ : prjR (C.out b) * x = prjR (C.out b) * y)
    (h₂ : prjR (C.out (!b)) * x = prjR (C.out (!b)) * y) :
    x = y := by
  apply C.out_ext
  intro b'
  cases b <;> cases b'
  · exact h₁
  · exact h₂
  · exact h₂
  · exact h₁

def sides : (Bool → sq) →+* Matrix C.Out C.Out R where
  toFun x := Matrix.of fun i j => if i.1 = j.1 then x i.1 i.2 j.2 else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_one' := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.one_apply, ← ite_and]
  map_mul' _ _ := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel]
    split <;> subst_vars <;> rfl

variable (x : Bool → Matrix C.Ax C.Ax R)

theorem sides_apply (i j) :
    C.sides x i j = if i.1 = j.1 then x i.1 i.2 j.2 else 0 := rfl

theorem sides_map {S : Type*} [Ring S] (f : R →+* S) :
    (C.sides x).map f = C.sides (fun b => (x b).map f) := by
  ext
  simp [sides_apply, apply_ite f]

theorem sides_mul_apply (t : Matrix C.Out I R) (b : Bool) :
    prjR (C.out b) * (C.sides x * t) = x b * (prjR (C.out b) * t) := by
  rw [prj_mul, prj_mul]
  ext
  simp [Matrix.mul_apply, sides_apply, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel]

theorem prj_sides (b : Bool) :
    prjR (C.out b) * C.sides x = x b * prjR (C.out b) := by
  simpa using C.sides_mul_apply x (1 : Matrix C.Out C.Out R) b

theorem sides_inc (b : Bool) :
    C.sides x * incR (C.out b) = incR (C.out b) * x b := by
  apply C.out_ext
  intro b'
  rw [sides_mul_apply, ← Matrix.mul_assoc (prjR _)]
  by_cases h : b' = b
  · rw [h, prj_inc, Matrix.mul_one, Matrix.one_mul]
  · rw [(C.apart_out h).prj_inc, Matrix.mul_zero, Matrix.zero_mul]

theorem sides_box (b : Bool) (y : sq) :
    C.sides x * box (C.out b) y = box (C.out b) (x b * y) := by
  rw [box_eq, box_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sides_inc,
    Matrix.mul_assoc (incR _) _ y]

theorem box_sides (b : Bool) (y : sq) :
    box (C.out b) y * C.sides x = box (C.out b) (y * x b) := by
  simp only [box_eq, Matrix.mul_assoc, prj_sides]

theorem sides_idem (h : ∀ b, IsIdempotentElem (x b)) :
    IsIdempotentElem (C.sides x) := by
  have hx : IsIdempotentElem x := funext h
  exact hx.map _

theorem sides_unit (h : ∀ b, IsUnit (x b)) :
    IsUnit (C.sides x) := by
  have hx : IsUnit x := Pi.isUnit_iff.mpr h
  exact hx.map _

theorem box_commute {y : sq} (h : Commute y (x b)) :
    Commute (box (C.out b) y) (C.sides x) := by
  unfold Commute SemiconjBy
  rw [sides_box, box_sides, h.eq]

theorem box_opposite (hne : b ≠ c) {y z : sq}
    (hy : IsIdempotentElem y) (hz : IsIdempotentElem z) :
    OrthIdem (box (C.out b) y) (box (C.out c) z) :=
  ⟨hy.map _, hz.map _, (C.apart_out hne).box_mul ..,
    (C.apart_out hne.symm).box_mul ..⟩

section

variable {S : Type*}

/-- Stack two matrices as one on both sides. -/
def stack (v : Bool → Matrix C.Ax I S) : Matrix C.Out I S :=
  Matrix.of fun a => v a.1 a.2

theorem stack_apply (v : Bool → Matrix C.Ax I S) (i j) :
    C.stack v i j = v i.1 i.2 j := rfl

theorem stack_map {S' : Type*} (f : S → S') (v : Bool → Matrix C.Ax I S) :
    (C.stack v).map f = C.stack (fun b => (v b).map f) := rfl

theorem prj_stack (v : Bool → Matrix C.Ax I R) (b : Bool) :
    prjR (C.out b) * C.stack v = v b := by
  rw [prj_mul]
  rfl

theorem sides_stack (v : Bool → Matrix C.Ax I R) :
    C.sides x * C.stack v = C.stack (fun b => x b * v b) := by
  apply C.out_ext
  intro b
  rw [C.sides_mul_apply, C.prj_stack, C.prj_stack]

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
