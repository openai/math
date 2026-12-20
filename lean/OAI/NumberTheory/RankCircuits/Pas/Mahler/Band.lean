module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Filtered properties of Mahler evaluation matrices. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {R ι : Type*} [Fintype ι] {m d : ℕ}

section
variable [Ring R] {z : ι → ℤ}

omit [Fintype ι] in
lemma IsMahler.eval_vec {f : ℤ → R} (hf : IsMahler m f) (z : ι → ℤ) :
    Pas.icast R (binM m z) *ᵥ (fun j : Fin m => mcoeff f j) = fun i => f (z i) := by
  funext i
  simpa only [mulVec, dotProduct, icast_apply, binM_apply, zsmul_eq_mul] using
    (hf.newton (z i)).symm

lemma recover_vec {B : Matrix (Fin m) ι ℤ} {c : ℤ} (hinv : B * binM m z = c • 1)
    {f : ℤ → R} (hf : IsMahler m f) :
    icast R B *ᵥ (fun i => f (z i)) = c • (fun j : Fin m => mcoeff f j) := by
  rw [← hf.eval_vec, mulVec_mulVec, ← icast_mul, hinv, icast_zsmul, icast_one,
    smul_mulVec, one_mulVec]

lemma conjugate_band [DecidableEq ι] {B : Matrix (Fin m) ι ℤ} {c : ℤ}
    (hinv : B * binM m z = c • 1)
    {f : ℤ → R} (hf : IsMahler d f) (i j : Fin m) (h : j.val + d ≤ i.val) :
    (icast R B * diagonal (fun a => f (z a)) * icast R (binM m z)) i j = 0 := by
  let g (x : ℤ) := f x * ((Ring.choose x j : ℤ) : R)
  have hg : IsMahler (j.val + d) g :=
    (hf.mul ((isMahler_choose j).cast R)).mono (by omega)
  have hv := congrFun (recover_vec hinv (hg.mono (show j.val + d ≤ m by omega))) i
  rw [Pi.smul_apply, hg.coeff_eq_zero h, smul_zero] at hv
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [diagonal_mul]
  exact hv

end

omit [Fintype ι] in
lemma map_icast {κ S : Type*} [Ring R] [Ring S] (q : R →+* S) (A : Matrix ι κ ℤ) :
    (icast R A).map q = icast S A := by
  ext i j; simp [icast_apply]

section
variable [CommRing R]
open fwdDiff

lemma diff_iter_unit (u : Rˣ) (d : ℕ) (x : ℤ) :
    Δ_[1]^[d] (fun z : ℤ => (↑(u^z) : R)) x = (↑(u^x) : R) * (u-1 : R)^d := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, zpow_add, zpow_one,
      Units.val_mul, ← sub_mul, pow_succ', ← mul_assoc, mul_sub, mul_one]

lemma isMahler_unit_mod (I : Ideal R) (u : Rˣ) (hu : (u-1 : R) ∈ I) (d : ℕ) :
    IsMahler d (fun z => Ideal.Quotient.mk (I^d) (↑(u^z) : R)) := by
  funext x
  rw [diff_iter_map, diff_iter_unit, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hu _)

lemma conjugate_unit_mem [DecidableEq ι] {z : ι → ℤ}
    {B : Matrix (Fin m) ι ℤ} {c : ℤ} (hinv : B * binM m z = c • 1)
    (I : Ideal R) (u : Rˣ) (hu : (u-1 : R) ∈ I) (a b : ℤ) (i j : Fin m) :
    (icast R B * diagonal (fun t => (↑(u^(a*z t + b)) : R)) *
      icast R (binM m z)) i j ∈ I ^ (i.val - j.val) := by
  by_cases h : j.val ≤ i.val
  · let q := Ideal.Quotient.mk (I ^ (i.val - j.val))
    have hd (f : ι → R) : (diagonal f).map q = diagonal (fun t => q (f t)) := by
      ext; simp [diagonal_apply, apply_ite q]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    show q _ = _
    rw [← Matrix.map_apply (f := q), Matrix.map_mul, Matrix.map_mul, map_icast, map_icast, hd]
    exact conjugate_band hinv ((isMahler_unit_mod I u hu (i.val-j.val)).affine a b) i j (by omega)
  rw [show i.val - j.val = 0 by omega]
  simp

end

section
variable [Ring R] [DecidableEq ι]

/--
Rank defect formulation convenient even over noncommutative rings:
an interpolation commutator with multiplier degree `< d` kills the first
`m+1-d` Newton columns.
-/
lemma interp_comm_col {f : ℤ → R} (hf : IsMahler d f) (z : ι → ℤ) (i : ι)
    (j : Fin m) (h : j.val + d ≤ m) :
    ((icast R (interpM m z) * diagonal (fun a : Fin m => f a) -
      diagonal (fun a => f (z a)) * icast R (interpM m z)) *
      icast R (pasM m)) i j = 0 := by
  rw [Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero, Matrix.mul_assoc, Matrix.mul_assoc,
    ← icast_mul, interpM_mul_pasM, diagonal_mul, Matrix.mul_apply]
  simp only [diagonal_mul]
  have hg : IsMahler m (fun x => f x * ((Ring.choose x j : ℤ) : R)) :=
    (hf.mul ((isMahler_choose j).cast R)).mono (by omega)
  exact hg.interp_mul (z i)

end

end OAI.NumberTheory.RankCircuits.Pas
