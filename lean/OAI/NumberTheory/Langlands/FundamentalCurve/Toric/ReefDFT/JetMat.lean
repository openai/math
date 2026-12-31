module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Forms
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Scaled jet matrix
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open Polynomial Finset

variable {R S : Type} [CommRing R] [CommRing S]

def inject (N M : ℕ) (z c : R) : Matrix (Fin N) (Fin M) R :=
  .of fun i j => c * (taylor z (X ^ i.val)).coeff j

variable {N M L : ℕ}

lemma mul_inject (a : Matrix (Fin L) (Fin N) R) (z c : R) (i : Fin L) (j : Fin M) :
    (a * inject N M z c) i j =
      c * (taylor z (∑ t : Fin N, a i t • X ^ t.val)).coeff j := by
  rw [Matrix.mul_apply, map_sum, finsetSum_coeff, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [inject, Matrix.of_apply, map_smul, coeff_smul, smul_eq_mul, mul_left_comm]

lemma inject_map (σ : R →+* S) (z c : R) :
    (inject N M z c).map σ = inject N M (σ z) (σ c) := by
  ext i j
  simp [inject, ← coeff_map]

set_option backward.isDefEq.respectTransparency.types false in
lemma view (a : Fin N → R) :
    evalB 1 (X : R[X]) (writeW (win N) a) = ∑ i, a i • X ^ i.val := by
  simp [writeW, evalB_single, win]

lemma short_zero (z c : R) (h : N - M = L) :
    short N L (lin (1,z)^M) * inject N M z c = 0 := by
  have fit := (Homog.linPow (1,z) M).fits h
  ext i j
  rw [Matrix.zero_apply, mul_inject, ← view, short, cutM_row, writeW_readW, map_mul,
    map_pow, evalB_lin]
  · change c * (taylor z (_ * ((1:R) • X - z • 1) ^ M)).coeff _ = _
    rw [one_smul, smul_eq_C_mul, mul_one, taylor_mul, taylor_pow, map_sub,
      taylor_X, taylor_C, add_sub_cancel_right, coeff_mul_X_pow', ite_eq_right (not_le.mpr j.isLt),
      mul_zero]
  · refine On.mul (On.single (Set.mem_range_self _)) (q := fun b => (lin (1,z)^M).coeff b ≠ 0)
      (fun _ => id) ?_
    intro a b ha hb
    exact (fit hb _).mpr ha

lemma reconstruct {p : R[X]} (h : ∀ i, N ≤ i → p.coeff i = 0) :
    (∑ i : Fin N, p.coeff i • X ^ i.val) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i • X ^ i)]
  ext j
  simp [finsetSum_coeff, coeff_X_pow]
  exact fun h' => (h _ h').symm

set_option backward.isDefEq.respectTransparency.types false in
lemma cancel (z c d : R) (h : M ≤ N) (e : c*d = 1) :
    inject M N (-z) d * inject N M z c = 1 := by
  ext i j
  rw [mul_inject]
  simp_rw [inject, Matrix.of_apply, mul_smul, ← smul_sum]
  rw [reconstruct, map_smul, coeff_smul, smul_eq_mul, ← mul_assoc, e, one_mul,
    taylor_taylor, add_neg_cancel, taylor_zero, coeff_X_pow, Matrix.one_apply]
  · simp [eq_comm, Fin.val_inj]
  · intro t ht
    exact coeff_eq_zero_of_natDegree_lt (by
      rw [natDegree_taylor]
      exact lt_of_le_of_lt (natDegree_X_pow_le _) (by omega))
end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
