module

public import OAI.NumberTheory.Langlands.PageMatrix.Block
public import Mathlib.Data.Matrix.Basis

/-!
# Square blocks

Matrix API for orthogonal page blocks. `cell`: coordinate axis
embedding. `box`: embedding on endomorphism rings. `zone`: projector
on the block.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PageMatrix

variable {I A B J C R : Type*}

def cell (a : A) : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

@[simp] theorem cell_apply (a : A) (x) : cell a x = a := rfl

variable [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Semiring R]

/-- Corner ring embedding. -/
def box (a : A ↪ I) : Matrix A A R →ₙ+* Matrix I I R where
  toFun := paste a a
  map_zero' := paste_zero ..
  map_add' := paste_add a a
  map_mul' _ _ := (paste_mul ..).symm

lemma box_eq (a : A ↪ I) (x : Matrix A A R) :
    box a x = inc a * x * prj a := rfl

lemma box_eq' (a : A ↪ I) (x : Matrix A A R) :
    box a x = paste a a x := rfl

lemma map_box {S : Type*} [Semiring S] (f : R →+* S) (a : A ↪ I) (x : Matrix A A R) :
    (box a x).map f = box a (x.map f) := map_paste ..

lemma box_inc (a : A ↪ I) (x : Matrix A A R) :
    box a x * inc a = inc a * x := paste_inc ..

lemma prj_box (a : A ↪ I) (x : Matrix A A R) :
    prj a * box a x = x * prj a := prj_paste ..

lemma prj_inc_assoc (a : A ↪ I) (x : Matrix A C R) :
    prj a * (inc a * x) = x := by
  classical
  rw [← Matrix.mul_assoc, prj_inc, Matrix.one_mul]

lemma box_inc_assoc (a : A ↪ I) (x : Matrix A A R) (y : Matrix A C R) :
    box a x * (inc (R := R) a * y) = inc (R := R) a * (x * y) := by
  rw [← Matrix.mul_assoc, box_inc, Matrix.mul_assoc]

lemma box_box [DecidableEq B] (a : A ↪ B) (b : B ↪ I) (x : Matrix A A R) :
    box b (box a x) = box (a.trans b) x := paste_paste ..

lemma box_refl (x : Matrix I I R) : box (.refl I) x = x := paste_refl _

namespace Apart

variable {a : A ↪ I} {b : B ↪ I} (h : Apart a b)
include h

omit [Fintype A] in
lemma prj_inc_assoc (x : Matrix B C R) : prj (R := R) a * (inc (R := R) b * x) = 0 := by
  rw [← Matrix.mul_assoc, h.prj_inc, Matrix.zero_mul]

omit [Fintype B] in
lemma box_inc (x : Matrix A A R) : box a x * inc (R := R) b = 0 := h.paste_inc ..

lemma box_inc_assoc (x : Matrix A A R) (y : Matrix B C R) :
    box a x * (inc (R := R) b * y) = 0 := by rw [← Matrix.mul_assoc, h.box_inc, Matrix.zero_mul]

omit [Fintype A] in
lemma prj_box (x : Matrix B B R) : prj (R := R) a * box b x = 0 := h.prj_paste ..

lemma box_mul (x : Matrix A A R) (y : Matrix B B R) :
    box a x * box b y = 0 := h.paste_mul ..

end Apart

/-- Axis-block projector. -/
def zone (a : A ↪ I) : Matrix I I R := inc a * prj a

lemma zone_eq [DecidableEq A] (a : A ↪ I) : zone a = box a (1 : Matrix A A R) := by
  rw [zone, box_eq, Matrix.mul_one]

lemma zone_inc (a : A ↪ I) : zone a * inc a = (inc a : Matrix I A R) := by
  classical
  rw [zone_eq, box_inc, Matrix.mul_one]

lemma prj_zone (a : A ↪ I) : prj a * zone a = (prj a : Matrix A I R) := by
  classical
  rw [zone_eq, prj_box, Matrix.one_mul]

lemma zone_box (a : A ↪ I) (x : Matrix A A R) : zone a * box a x = box a x := by
  classical
  rw [zone_eq, ← map_mul, Matrix.one_mul]

lemma box_zone (a : A ↪ I) (x : Matrix A A R) : box a x * zone a = box a x := by
  classical
  rw [zone_eq, ← map_mul, Matrix.mul_one]

lemma zone_idem (a : A ↪ I) : IsIdempotentElem (zone a : Matrix I I R) := by
  classical
  rw [IsIdempotentElem, zone_eq, ← map_mul, Matrix.mul_one]

omit [Fintype I] in
lemma map_zone {S : Type*} [Semiring S] (f : R →+* S) (a : A ↪ I) :
    (zone a).map f = zone a := by
  rw [zone, Matrix.map_mul, map_inc, map_prj, zone]

lemma Apart.zone_mul {a : A ↪ I} {b : B ↪ I} (h : Apart a b) :
    zone a * zone b = (0 : Matrix I I R) := by
  classical
  rw [zone_eq, zone_eq, h.box_mul]

omit [Fintype I] in
lemma paste_cell [DecidableEq J] (i : I) (j : J) (x : Matrix Unit Unit R) :
    paste (cell i) (cell j) x = Matrix.single i j (x () ()) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [paste, Matrix.mul_apply, inc, prj, Matrix.one_apply,
      ha, hb, eq_comm (a := a) (b := i)]

omit [Fintype I] in
lemma paste_single [DecidableEq J] [DecidableEq A] [DecidableEq B]
    (a : A ↪ I) (b : B ↪ J) (i : A) (j : B) (x : R) :
    paste a b (Matrix.single i j x) = Matrix.single (a i) (b j) x := by
  let y : Matrix Unit Unit R := Matrix.of fun _ _ => x
  change paste _ _ (Matrix.single i j (y () ())) = Matrix.single _ _ (y () ())
  rw [← paste_cell, paste_paste, ← paste_cell]
  rfl

lemma box_single [DecidableEq A] (a : A ↪ I) (i j : A) (x : R) :
    box a (Matrix.single i j x) = Matrix.single (a i) (a j) x := paste_single ..

lemma zone_cell (i : I) : zone (cell i) = Matrix.single i i (1 : R) := by
  rw [zone_eq, box_eq', paste_cell, Matrix.one_apply_eq]

end OAI.NumberTheory.Langlands.PageMatrix
