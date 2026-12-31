module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Homogeneous matrices
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

namespace ResidueMatrix

open Matrix Polynomial

variable {Γ k n : Type} [AddCommGroup Γ] [Field k]

/-- Graded support. -/
def Graded (w : n → Γ) (a : Γ) (Y : Matrix n n k) : Prop :=
  ∀ i j, Y i j ≠ 0 → w i - w j = a

open scoped Classical in
def piece (w : n → Γ) (a : Γ) (Y : Matrix n n k) :=
  Matrix.of fun i j => if w i - w j = a then Y i j else 0

open scoped Classical in
lemma piece_apply (w : n → Γ) (a : Γ) (Y : Matrix n n k) (i j) :
    piece w a Y i j = if w i - w j = a then Y i j else 0 := rfl

lemma graded_piece (w : n → Γ) (a : Γ) (Y : Matrix n n k) : Graded w a (piece w a Y) := by
  intro i j h
  contrapose! h
  rw [piece_apply, ite_eq_right h]

lemma piece_sub (w : n → Γ) (a : Γ) (Y Z : Matrix n n k) :
    piece w a (Y-Z) = piece w a Y - piece w a Z := by
  ext i j; simp only [piece_apply, Matrix.sub_apply]
  split <;> simp

lemma graded_zero (w : n → Γ) (a : Γ) : Graded w a (0 : Matrix n n k) :=
  fun _ _ h => (h rfl).elim

lemma graded_one [DecidableEq n] (w : n → Γ) : Graded w 0 (1 : Matrix n n k) := by
  intro i j h
  by_cases he : i=j
  · simp [he]
  · simp [one_apply,he] at h

namespace Graded

variable {w : n → Γ} {a b : Γ} {Y Z : Matrix n n k}

lemma zero_of (h : Graded w a Y) {i j} (hij : w i - w j ≠ a) : Y i j = 0 :=
  not_ne_iff.mp fun hn => hij (h _ _ hn)

lemma add (h : Graded w a Y) (h' : Graded w a Z) : Graded w a (Y+Z) := by
  intro i j hne
  contrapose! hne
  rw [Matrix.add_apply,h.zero_of hne,h'.zero_of hne,add_zero]

lemma neg (h : Graded w a Y) : Graded w a (-Y) :=
  fun i j hn => h i j (by simpa using hn)

lemma sub (h : Graded w a Y) (h' : Graded w a Z) : Graded w a (Y-Z) :=
  sub_eq_add_neg Y Z ▸ h.add h'.neg

lemma eq_degree (h : Graded w a Y) (h' : Graded w b Y) (hn : Y ≠ 0) : a=b := by
  contrapose! hn
  ext i j
  exact not_ne_iff.mp fun hne => hn ((h _ _ hne).symm.trans (h' _ _ hne))

lemma piece_eq (h : Graded w a Y) : piece w a Y = Y := by
  ext i j
  rw [piece_apply]
  split
  · rfl
  · exact (h.zero_of ‹_›).symm

variable [Fintype n]

lemma mul (h : Graded w a Y) (h' : Graded w b Z) : Graded w (a+b) (Y*Z) := by
  intro i j hne
  rw [mul_apply] at hne
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← h _ _ (left_ne_zero_of_mul ht), ← h' _ _ (right_ne_zero_of_mul ht), sub_add_sub_cancel]

lemma mul_piece (h : Graded w a Y) (b) (Z) :
    Y * piece w b Z = piece w (a+b) (Y*Z) := by
  classical
  ext i j
  rw [mul_apply,piece_apply,mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [piece_apply]
  by_cases hz : Y i t = 0
  · simp [hz]
  · rw [← sub_add_sub_cancel (w i) (w t) (w j), h _ _ hz, add_right_inj]
    split <;> simp

lemma piece_mul (h : Graded w b Z) (a) (Y) :
    piece w a Y * Z = piece w (a+b) (Y*Z) := by
  classical
  ext i j
  rw [mul_apply,piece_apply,mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [piece_apply]
  by_cases hz : Z t j = 0
  · simp [hz]
  · rw [← sub_add_sub_cancel (w i) (w t) (w j), h _ _ hz, add_left_inj]
    split <;> simp

variable [DecidableEq n]

lemma pow (h : Graded w a Y) (m : ℕ) : Graded w (m • a) (Y^m) := by
  induction m with
  | zero => simpa using graded_one w
  | succ m ih => rw [pow_succ,succ_nsmul]; exact ih.mul h

lemma inv {g : (Matrix n n k)ˣ} (h : Graded w 0 g.val) :
    Graded w 0 (g⁻¹).val := by
  have he := h.mul_piece 0 (g⁻¹).val
  rw [Units.mul_inv, add_zero, (graded_one w).piece_eq] at he
  apply_fun ((g⁻¹).val * ·) at he
  rw [← mul_assoc, Units.inv_mul,one_mul,mul_one] at he
  rw [← he]; exact graded_piece _ _ _

end Graded
end ResidueMatrix
end OAI.RepresentationTheory.Langlands.SCusp
