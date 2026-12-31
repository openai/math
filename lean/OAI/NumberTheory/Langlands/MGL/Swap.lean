module

public import OAI.NumberTheory.Langlands.MGL.Cat
import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Choose.Basic

/-! # Swap of binary blocks. Also determinants of permutation matrices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL
open Matrix

variable {a b n : ℕ} {R : Type} [CommRing R]

variable (R) in
theorem det_weyl (w : Equiv.Perm (Fin n)) :
    det (weyl R w) = Units.map (Int.castRingHom R).toMonoidHom w.sign := by
  apply Units.ext
  change ((1 : Matrix (Fin n) (Fin n) R).submatrix id w).det = _
  rw [Matrix.det_permute', Matrix.det_one, mul_one]
  rfl

theorem sign_revPerm (n : ℕ) :
    (Fin.revPerm (n := n)).sign = (-1) ^ n.choose 2 := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  trans ∏ j : Fin n, (-1 : ℤˣ) ^ j.val
  · refine Finset.prod_congr rfl fun j _ => ?_
    erw [← Fin.card_Iio j, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Fin.revPerm_apply, Fin.revPerm_apply,
      ite_eq_right (Fin.rev_lt_rev.not.mpr (Finset.mem_Iio.mp hi).not_gt)]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc, Nat.choose_succ_succ, Nat.choose_one_right, add_comm n (n.choose 2)]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      exact (pow_add (-1 : ℤˣ) (n.choose 2) n).symm

variable (R) in
theorem det_long (n : ℕ) : det (long n R) = (-1) ^ n.choose 2 := by
  erw [long, det_weyl, sign_revPerm, _root_.map_pow]
  congr 1
  apply Units.ext
  change ((-1 : ℤ) : R) = _
  rw [Int.cast_neg, Int.cast_one]
  rfl

/-- Swap binary blocks. Takes a column in blocks `a,b` to a column in blocks `b,a`. -/
def swap₂ (a b : ℕ) {n : ℕ} (h : a + b = n) : MGL n R :=
  long n R * block₂ a b h (long a R, long b R)

private theorem choose_two_add (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b.choose 2 + a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have aux (k) : (k+1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [← add_assoc, aux, aux b, ih, mul_add, mul_one]
    omega

variable (h : a + b = n)

variable (R) in
theorem det_swap₂ : det (swap₂ a b h (R := R)) = (-1) ^ (a*b) := by
  rw [swap₂, map_mul, det_long, det_block₂]
  dsimp only
  rw [det_long, det_long]
  subst n
  have hm : (-1 : Rˣ) * -1 = 1 := Units.ext (show (-1 : R) * -1 = 1 by simp)
  erw [← pow_add, ← pow_add, choose_two_add]
  let c := a.choose 2 + b.choose 2
  change (-1 : Rˣ) ^ (c + a*b + c) = _
  erw [add_right_comm c, pow_add, pow_add (-1 : Rˣ) c, ← mul_pow, hm, one_pow, one_mul]

private theorem long_mv (x : Fin n → R) (i : Fin n) :
    ((long n R).val *ᵥ x) i = x i.rev := by
  simp [mulVec, dotProduct, long_apply, ← Fin.rev_eq_iff]

theorem swap₂_mulVec_cat (x : Fin a → R) (y : Fin b → R) :
    (swap₂ a b h).val *ᵥ cat h x y = cat ((Nat.add_comm b a).trans h) y x := by
  have h' := (Nat.add_comm b a).trans h
  rw [swap₂, Units.val_mul, ← mulVec_mulVec, block₂_mulVec_cat]
  apply cat_ext h'
  · intro i
    have hi : (catL h' i).rev = catR h i.rev := by ext; simp [Fin.val_rev]; omega
    rw [cat_left, long_mv, hi, cat_right, long_mv, Fin.rev_rev]
  · intro i
    have hi : (catR h' i).rev = catL h i.rev := by ext; simp [Fin.val_rev]; omega
    rw [cat_right, long_mv, hi, cat_left, long_mv, Fin.rev_rev]

variable (R) in
theorem inv_swap₂ :
    (swap₂ a b h (R := R))⁻¹ = swap₂ b a ((Nat.add_comm b a).trans h) := by
  apply inv_eq_of_mul_eq_one_left
  apply ext_mulVec_cat h
  intro x y
  rw [Units.val_mul, ← mulVec_mulVec, swap₂_mulVec_cat, swap₂_mulVec_cat, Units.val_one,
    one_mulVec]

theorem cat_vecMul_swap₂ (x : Fin a → R) (y : Fin b → R) (h' : b + a = n) :
    cat h' y x ᵥ* (swap₂ a b h).val = cat h x y := by
  have dot (z : Fin n → R) :
      cat h' y x ᵥ* (swap₂ a b h).val ⬝ᵥ z = cat h x y ⬝ᵥ z := by
    obtain ⟨u, v, rfl⟩ := cat_surj h z
    rw [← dotProduct_mulVec, swap₂_mulVec_cat, cat_dotProduct, cat_dotProduct, add_comm]
  funext i
  simpa only [dotProduct_single, mul_one] using dot (Pi.single i 1)

variable (R) in
theorem transpose_swap₂ : (swap₂ a b h (R := R)).val.transpose =
    (swap₂ b a ((Nat.add_comm b a).trans h)).val := by
  rw [Matrix.ext_iff_mulVec]
  intro z
  obtain ⟨x, y, rfl⟩ := cat_surj ((Nat.add_comm b a).trans h) z
  rw [mulVec_transpose, cat_vecMul_swap₂, swap₂_mulVec_cat]

theorem swap₂_mul_block₂ (d : MGL a R × MGL b R) :
    swap₂ a b h * block₂ a b h d =
    block₂ b a ((Nat.add_comm b a).trans h) (d.2, d.1) * swap₂ a b h := by
  apply ext_mulVec_cat h
  intro x y
  simp only [Units.val_mul, ← mulVec_mulVec, swap₂_mulVec_cat, block₂_mulVec_cat]

end OAI.NumberTheory.Langlands.MGL
