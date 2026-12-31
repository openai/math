module

public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Formulas in normalized units
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]

namespace Score

variable (F G : Score L)

instance : IsFiniteMeasure F.nlaw where
  measure_univ_lt_top := by
    rw [nlaw, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance : IsFiniteMeasure (F.npairLaw G) where
  measure_univ_lt_top := by
    rw [npairLaw, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem nd2_nonneg : 0 ≤ F.nd2 G := div_nonneg (d2_nonneg _ _) (Real.sqrt_nonneg _)

variable [CutOK L]

theorem nlaw_real (s : Set ℝ) : F.nlaw.real s = F.law.real s / rk (⊤ : L) := by
  rw [Measure.real, nlaw, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (rk_nonneg _)), mul_comm, div_eq_mul_inv]
  rfl

@[simp] theorem nlaw_real_Ici (t : ℝ) : F.nlaw.real (Ici t) = nrk (F.ge t) := by
  rw [nlaw_real, law_real_Ici, nrk]

@[simp] theorem nlaw_real_Ioi (t : ℝ) : F.nlaw.real (Ioi t) = nrk (F.gt t) := by
  rw [nlaw_real, law_real_Ioi, nrk]

theorem npairLaw_real (s : Set (ℝ × ℝ)) :
    (F.npairLaw G).real s = (F.pairLaw G).real s / rk (⊤ : L) := by
  rw [Measure.real, npairLaw, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (rk_nonneg _)), mul_comm, div_eq_mul_inv]
  rfl

@[simp] theorem npairLaw_real_Ici_prod_Ici (s t : ℝ) :
    (F.npairLaw G).real (Ici s ×ˢ Ici t) = nrk (F.ge s ⊓ G.ge t) := by
  rw [npairLaw_real, pairLaw_real_Ici_prod_Ici, nrk]

theorem isProbabilityMeasure_nlaw (h : 0 < rk (⊤ : L)) : IsProbabilityMeasure F.nlaw := by
  rw [isProbabilityMeasure_iff, ← ofReal_measureReal (μ := F.nlaw) (measure_ne_top _ _),
    nlaw_real, law_real_univ, div_self h.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_npairLaw (h : 0 < rk (⊤ : L)) :
    IsProbabilityMeasure (F.npairLaw G) := by
  rw [isProbabilityMeasure_iff, ← ofReal_measureReal (μ := F.npairLaw G) (measure_ne_top _ _),
    npairLaw_real, pairLaw_real_univ, div_self h.ne', ENNReal.ofReal_one]

theorem integral_nlaw (φ : ℝ → ℝ) :
    ∫ x, φ x ∂F.nlaw = (∫ x, φ x ∂F.law) / rk (⊤ : L) := by
  rw [nlaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (rk_nonneg _)),
    smul_eq_mul, mul_comm, div_eq_mul_inv]

theorem integral_npairLaw (φ : ℝ × ℝ → ℝ) :
    ∫ x, φ x ∂F.npairLaw G = (∫ x, φ x ∂F.pairLaw G) / rk (⊤ : L) := by
  rw [npairLaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (rk_nonneg _)),
    smul_eq_mul, mul_comm, div_eq_mul_inv]

theorem nmean_eq_integral : F.nmean = ∫ x, x ∂F.nlaw := by
  rw [integral_nlaw]; rfl

theorem npair_eq_integral : F.npair G = ∫ p, p.1 * p.2 ∂F.npairLaw G := by
  rw [integral_npairLaw]; rfl

theorem nd1_eq_integral : F.nd1 G = ∫ p, |p.1 - p.2| ∂F.npairLaw G := by
  rw [integral_npairLaw]; rfl

theorem nd2_sq_eq : F.nd2 G ^ 2 = F.d2 G ^ 2 / rk (⊤ : L) := by
  rw [nd2, div_pow, Real.sq_sqrt (rk_nonneg _)]

theorem nd2_sq_eq_integral : F.nd2 G ^ 2 = ∫ p, (p.1 - p.2)^2 ∂F.npairLaw G := by
  rw [nd2_sq_eq, d2_sq_eq_integral, integral_npairLaw]

@[simp] theorem nd2_zero_sq : F.nd2 0 ^ 2 = F.npair F := by
  rw [nd2_sq_eq, d2_zero_sq, npair]

theorem npair_self_eq_integral : F.npair F = ∫ x, x^2 ∂F.nlaw := by
  rw [integral_nlaw, npair, pair_self_eq_integral]

theorem npair_comm : F.npair G = G.npair F := by
  unfold npair; rw [pair_comm]

theorem npair_scale {a : ℝ} (ha : 0 ≤ a) : F.npair (G.scale a) = a * F.npair G := by
  unfold npair; rw [pair_scale _ _ ha, mul_div_assoc]

theorem scale_npair {a : ℝ} (ha : 0 ≤ a) : (F.scale a).npair G = a * F.npair G := by
  rw [npair_comm, npair_scale _ _ ha, npair_comm]

theorem nd2_comm : F.nd2 G = G.nd2 F := by
  unfold nd2; rw [d2_comm]

@[simp] theorem nd2_self : F.nd2 F = 0 := by
  rw [nd2, d2_self, zero_div]

variable {F G} {H : Score L}

theorem nd2_sq (hf : F.L2) (hg : G.L2) :
    F.nd2 G ^ 2 = F.npair F + G.npair G - 2 * F.npair G := by
  rw [nd2_sq_eq, d2_sq hf hg, sub_div, add_div, mul_div_assoc]
  rfl

theorem nd2_triangle (hf : F.L2) (hg : G.L2) (hh : H.L2) :
    F.nd2 H ≤ F.nd2 G + G.nd2 H := by
  unfold nd2
  rw [← add_div]
  exact div_le_div_of_nonneg_right (d2_triangle hf hg hh) (Real.sqrt_nonneg _)

end OAI.NumberTheory.Langlands.Score
