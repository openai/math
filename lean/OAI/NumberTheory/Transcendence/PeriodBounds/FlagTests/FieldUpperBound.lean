module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal

/-!
# Thermal upper bound over a field

Variant of `Score.thermal_upper` with changed quantification over
coefficients; in particular only a pointwise upper comparison via a
field is needed. Adapted directly from `Score.Thermal`, including
the proofs.

Proof side (not meant to be imported by statement modules).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PeriodRelations.Score

variable {K : Type} [Field K]
variable {X : Type} [Fintype X] [Nonempty X] {A : Layout Plane X} {s : X → ℝ}
variable {t : ℝ} (P : Thermal t) (v : Profile) (i σ : K →+* ℂ)

lemma thermal_upper_rate_field
    (hp : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (L : Layout Plane Y) (U : Y → K),
      P.ρ L (σ ∘ U) ≤ v.ρ L (i ∘ U) * eu (σ ∘ U) ^ t)
    (hs : IsScore A s) (T : X → K) :
    P.ρ A (weigh t (σ ∘ T) s) ≤ rate v A (i ∘ T) s * eu (σ ∘ T) ^ t := by
  classical
  rw [thermal_le_iff P hs (mul_nonneg (rate_nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _))]
  intro n _ q
  rw [← piece_map]
  apply (mul_le_mul_of_nonneg_right (hp ..) (Real.exp_pos _).le).trans
  rw [mul_right_comm, mul_pow, piece_map, piece_map, Real.rpow_pow_comm (eu_nonneg _)]
  exact mul_le_mul (piece_le v hs q (i ∘ T))
    (Real.rpow_le_rpow (eu_nonneg _) (eu_piece_le ..) P.tpos.le)
    (Real.rpow_nonneg (eu_nonneg _) _) (pow_nonneg (rate_nonneg ..) n)

lemma thermal_upper_field
    (hp : ∀ {Y : Type} [Fintype Y] [Nonempty Y] (L : Layout Plane Y) (U : Y → K),
      P.ρ L (σ ∘ U) ≤ v.ρ L (i ∘ U) * eu (σ ∘ U) ^ t)
    (hs : IsScore A s) (T : X → K) :
    P.log A (weigh t (σ ∘ T) s) ≤ fee v A (i ∘ T) s + t * Real.log (eu (σ ∘ T)) := by
  by_cases hT : T = 0
  · subst T
    have h (f : K →+* ℂ) : f ∘ (0 : X → K) = 0 := by ext; simp
    rw [h, weigh_eq_zero.mpr rfl, Thermal.log, P.zero, h]
    simp [eu]
  have hn (f : K →+* ℂ) : f ∘ T ≠ 0 := fun hh => hT (funext fun x =>
    f.injective (by rw [Pi.zero_apply, map_zero]; exact congrFun hh x))
  rw [← Real.exp_le_exp, Real.exp_add, exp_fee _ _ _ (hn i),
    P.exp_log _ (weigh_eq_zero.not.mpr (hn σ)), mul_comm t, Real.exp_mul, Real.exp_log (eu_pos (hn σ))]
  exact thermal_upper_rate_field P v i σ hp hs T

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
