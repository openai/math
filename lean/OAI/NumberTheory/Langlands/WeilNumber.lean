module

public import OAI.NumberTheory.Langlands.MaximalCM
public import OAI.Analysis.Langlands.Exponent
public import OAI.NumberTheory.Langlands.Slope
public import OAI.NumberTheory.Langlands.WDSize

/-!
# Pairing Weil numbers with conjugates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

variable {K : Type} [Field K]

/-- Complex conjugation in a realization of `K` as the complex numbers. -/
noncomputable def conjugationOf (ι : K ≃+* ℂ) : K ≃+* K :=
  (ι.trans Complex.conjAe.toRingEquiv).trans ι.symm

lemma apply_conjugationOf (ι : K ≃+* ℂ) (x) : ι (conjugationOf ι x) = conj (ι x) :=
  ι.apply_symm_apply _

variable [CharZero K] {q : ℕ} (hq : 1 < q) {x : K} {w : ℤ}
  (hx : HasAllNorm x ((q : ℝ) ^ ((w : ℝ) / 2)))

include hq hx

namespace HasAllNorm

open Analysis.Langlands

lemma ne_zero_of_weil : x ≠ 0 := by
  rintro rfl
  have : 0 < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq)
  exact (Real.rpow_pos_of_pos this _).ne (hasAllNorm_zero.unique hx)

lemma complexExp_weil (ι : K →+* ℂ) : complexExp q ι x = (w : ℝ) / 2 :=
  complexExp_of_norm_eq (by exact_mod_cast hq) (hx.map ι).norm

lemma norm_sq_weil (ι : K →+* ℂ) : ‖ι x‖ ^ 2 = (q : ℝ) ^ w := by
  rw [(hx.map ι).norm, ← Real.rpow_mul_natCast (by positivity)]
  simp

lemma mem_maximalCM_weil : x ∈ maximalCM K := by
  apply mem_maximalCM_of_norm_sq hx.1 ((q : ℚ) ^ w)
  intro ι
  rw [hx.norm_sq_weil hq]
  rw [Rat.cast_zpow, Rat.cast_natCast]

lemma mul_conjugate_weil (ι : K →+* ℂ) {y} (hy : ι y = conj (ι x)) :
    x * y = (q : K) ^ w := by
  apply ι.injective
  rw [map_mul, hy, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, hx.norm_sq_weil hq,
    Complex.ofReal_zpow, Complex.ofReal_natCast, map_zpow₀, map_natCast]

lemma add_conjugate_slope_weil (ι : K →+* ℂ) {L : Type} [NormedField L]
    (P : K →+* L) (hp : padSlope q P q = 1)
    {y} (hy : ι y = conj (ι x)) :
    padSlope q P x + padSlope q P y = (w : ℝ) := by
  have hx0 := hx.ne_zero_of_weil hq
  have hy0 : y ≠ 0 := by apply (map_ne_zero ι).mp; simp [hy, hx0]
  rw [← padSlope_mul _ _ hx0 hy0, hx.mul_conjugate_weil hq ι hy, padSlope_zpow, hp, mul_one]

end HasAllNorm

end OAI.NumberTheory.Langlands
