module

public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Centered moments

Elementary identities used in activation of tight-height pulses
(`tests-interpolation`, construction High).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open Finset Polynomial


variable {R : Type*} [CommRing R]

/-- Centered moments with center `M`, on a sequence of moments `L`. -/
def center (M : R) (L : ℕ → R) (i : ℕ) : R :=
  ∑ j ∈ range (i + 1), i.choose j * (-M) ^ (i - j) * L j

lemma map_center {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (M : R) (L : ℕ → R) (i : ℕ) :
    f (center M L i) = center (f M) (fun j => f (L j)) i := by
  simp [center]

lemma center_eq (M : R) (L : ℕ → R) (i : ℕ) :
    center M L i = (∑ j ∈ range i, i.choose j * (-M) ^ (i - j) * L j) + L i := by
  simp [center, sum_range_succ]

noncomputable def moment (L : ℕ → R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun i => LinearMap.toSpanSingleton R R (L i)

variable (L : ℕ → R)

lemma moment_X_pow (i : ℕ) : moment L (X ^ i) = L i := by
  simp [moment, lsum, X_pow_eq_monomial, sum_monomial_index]

lemma moment_eq {n : ℕ} {p : R[X]} (h : p.natDegree < n) :
    moment L p = ∑ i ∈ range n, p.coeff i * L i := by
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' h]
  simp only [← smul_eq_C_mul, map_sum, map_smul, moment_X_pow, smul_eq_mul]

lemma moment_C (r : R) : moment L (C r) = r * L 0 := by
  simpa using (moment_eq L (p := C r) (n := 1) (by simp))

lemma moment_taylor_X_pow (M : R) (i : ℕ) :
    moment L (taylor (-M) (X ^ i)) = center M L i := by
  rw [taylor_X_pow, add_pow, map_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, mul_comm (X ^ _), ← C_pow, ← C_eq_natCast, ← C_mul,
    ← smul_eq_C_mul, map_smul, smul_eq_mul, moment_X_pow, mul_comm ((-M) ^ _)]

lemma moment_taylor (M : R) (p : R[X]) :
    moment L (taylor (-M) p) = moment (center M L) p := by
  rw [p.as_sum_range_C_mul_X_pow]
  simp only [← smul_eq_C_mul, map_sum, map_smul, moment_taylor_X_pow, moment_X_pow]

lemma center_shift (M A : R) (i : ℕ) :
    center (M + A) L i = center A (center M L) i := by
  rw [← moment_taylor_X_pow (center M L), ← moment_taylor, taylor_taylor,
    ← neg_add, moment_taylor_X_pow]

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
