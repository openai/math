module

public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

namespace Two

section Ring

variable {R : Type*} [CommRing R]

lemma tr_one : (1 : Mat R).trace = 2 := by simp

lemma det_pencil (a b : R) (M : Mat R) :
    (a • M - b • 1).det = b ^ 2 - a * M.trace * b + a ^ 2 * M.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

lemma det_sub_one {M : Mat R} (h : M.det = 1) :
    (M - 1).det = 2 - M.trace := by
  rw [← one_smul R M, ← one_smul R (1 : Mat R), det_pencil, h]
  simp only [one_smul]
  ring

open Polynomial in
lemma sq (M : Mat R) : M ^ 2 = M.trace • M - M.det • 1 := by
  nontriviality R
  rw [eq_sub_iff_add_eq, add_comm, ← sub_eq_zero, add_sub_assoc, add_comm]
  simpa only [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C,
    Algebra.smul_def, mul_one] using Matrix.aeval_self_charpoly M

lemma tr_sq (M : Mat R) : (M ^ 2).trace = M.trace ^ 2 - 2 * M.det := by
  rw [sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, tr_one]
  simp only [smul_eq_mul]
  ring

lemma tr_two {M : Mat R} (h : M.det = 1) (t : M.trace = 2) :
    (M - 1)^2 = 0 := by
  rw [sq, det_sub_one h, Matrix.trace_sub, tr_one, t]
  simp

lemma det_add (A B : Mat R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

lemma anticommutator (A B : Mat R) :
    A * B + B * A =
      A.trace • B + B.trace • A + ((A * B).trace - A.trace * B.trace) • 1 := by
  calc
    _ = (A+B)^2 - A^2 - B^2 := by noncomm_ring
    _ = _ := by rw [sq, sq, sq, det_add, Matrix.trace_add]; module

lemma pow_unip {M : Mat R} (h : (M-1)^2 = 0) (n : ℕ) :
    M ^ n = 1 + (n : R) • (M-1) := by
  have : (M-1)*M = M-1 := by
    simpa [pow_two, mul_sub, sub_eq_zero] using h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, smul_mul_assoc, this, one_mul, Nat.cast_succ]; module

lemma tr_step {M : Mat R} (h : M.det = 1) (A : Mat R) :
    (M^2 * A).trace = M.trace * (M*A).trace - A.trace := by
  rw [sq, h, one_smul, sub_mul, smul_mul_assoc, one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

end Ring

section Field

variable {K : Type*} [Field K]

lemma unit {M : Mat K} (h : M.det ≠ 0) : IsUnit M :=
  (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)

lemma tr_zero {N : Mat K} (h : N^2 = 0) : N.trace = 0 := by
  have hd : N.det = 0 := sq_eq_zero_iff.mp (by rw [← Matrix.det_pow, h, Matrix.det_zero])
  have hs := tr_sq N
  rw [h, Matrix.trace_zero, hd, mul_zero, sub_zero] at hs
  exact sq_eq_zero_iff.mp hs.symm

lemma edge {M N : Mat K} {k : K} (h : N ^ 2 = 0) (e : M*N = k • (N*M)) :
    (k+1) • (N*M) = M.trace • N := by
  have hs : (N*M)^2 = 0 := by
    rw [pow_two, ← mul_assoc, mul_assoc N M N, e, mul_smul_comm, ← mul_assoc, ← pow_two, h,
      zero_mul, smul_zero, zero_mul]
  have c := anticommutator N M
  rw [e, tr_zero h, tr_zero hs] at c
  rw [add_smul, one_smul, add_comm, c]
  module

lemma critical {M N : Mat K} {k : K} (h : N ^ 2 = 0) (hn : N ≠ 0)
    (e : M*N = k • (N*M)) : k * M.trace ^ 2 = (k+1)^2 * M.det := by
  have hd : ((k+1) • M - M.trace • 1).det = 0 := by
    by_contra hh
    apply hn
    apply (unit hh).mul_right_cancel
    rw [mul_sub, mul_smul_comm, edge h e, mul_smul_comm, mul_one, sub_self, zero_mul]
  rw [det_pencil] at hd
  linear_combination -hd

lemma double_root {M N : Mat K} (h : N^2 = 0) (hn : N ≠ 0)
    (e : M*N = N*M) (hd : M.det = 1) :
    M.trace = 2 ∨ M.trace = -2 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa only [hd, one_mul, mul_one, one_add_one_eq_two] using
    critical h hn (e.trans (one_smul K _).symm)

lemma signed {M : Mat K} (hd : M.det = 1) (hs : ∃ a : K, M = a • 1) :
    M = 1 ∨ M = -1 := by
  obtain ⟨a,rfl⟩ := hs
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hd
  rcases sq_eq_one_iff.mp hd with rfl|rfl <;> simp

lemma det_neg (M : Mat K) : (-M).det = M.det := by simp [Matrix.det_fin_two]

lemma finite_neg {M : Mat K} (f : IsOfFinOrder M) : IsOfFinOrder (-M) := by
  obtain ⟨n,hn,h⟩ := f.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2*n, by positivity, ?_⟩
  rw [pow_mul, neg_sq, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]

variable [CharZero K]

lemma finite_pos {M : Mat K} (hd : M.det = 1) (f : IsOfFinOrder M) (t : M.trace = 2) :
    M = 1 := by
  obtain ⟨n,hn,h⟩ := f.exists_pow_eq_one
  rw [pow_unip (tr_two hd t), add_eq_left] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne'))

lemma finite_minus {M : Mat K} (hd : M.det = 1) (f : IsOfFinOrder M) (t : M.trace = -2) :
    M = -1 := by
  rw [← neg_eq_iff_eq_neg]
  exact finite_pos ((det_neg _).trans hd) (finite_neg f) (by rw [Matrix.trace_neg, t, neg_neg])

lemma sq_one {M : Mat K} (hd : M.det = 1) (h : M^2 = 1) : M = 1 ∨ M = -1 := by
  have hf : IsOfFinOrder M := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩
  have t := tr_sq M
  rw [h, tr_one, hd] at t
  have : M.trace^2 = 2^2 := by linear_combination -t
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp this).imp (finite_pos hd hf) (finite_minus hd hf)

end Field
end Two
