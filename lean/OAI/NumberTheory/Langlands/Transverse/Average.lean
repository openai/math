module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import OAI.NumberTheory.Langlands.Transverse.Rank
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Projection estimate averaged after min

For generic ranks of formal bundles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem int_of {f : Ω → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sq_image {α z : ℝ} {m : ℕ} (hm : 0 < m)
    (ha : α ∈ Set.Icc (0 : ℝ) 1) (hz : 0 ≤ z) (hn : z ≤ noise m α) :
    4 * m * z^2 ≤ α * (1 - α) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h : (2*z)^2 ≤ α*(1-α) / m := by
    rw [← Real.le_sqrt (by positivity)]
    · unfold noise at hn; linarith
    · exact div_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) hp.le
  linear_combination (le_div_iff₀ hp).mp h

theorem disk_avg {x z : Ω → ℝ} {m : ℕ} (hm : 0 < m)
    (cx : Continuous x) (cz : Continuous z)
    (h : ∀ e, 4 * m * z e^2 ≤ x e * (1 - x e)) :
    (∫ e, z e ∂μ) ≤ noise m (∫ e, x e ∂μ) := by
  let a := ∫ e, x e ∂μ
  let b := ∫ e, z e ∂μ
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu (e) : (8*m*b) * z e ≤ (1-2*a) * x e + (a^2 + 4*m*b^2) := by
    linear_combination h e + 4*(m:ℝ) * sq_nonneg (z e - b) + sq_nonneg (x e - a)
  have j := (int_of μ cx).const_mul (1-2*a)
  have q := integral_mono ((int_of μ cz).const_mul _) (j.add (integrable_const _)) hu
  simp only [Pi.add_apply] at q
  rw [integral_add j (integrable_const _),integral_const_mul,integral_const_mul,
      integral_const,probReal_univ,one_smul] at q
  have bound : b * 2 ≤ √(a * (1-a) / m) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hp]
    linear_combination q
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr bound

public theorem Sharp.average {x y : Ω → ℝ} {m : ℕ} {I : Finset (Fin m)} {r : ℝ}
    (hm : 0 < m) (cx : Continuous x) (cy : Continuous y)
    (hx : ∀ e, x e / r ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ e, Sharp I r (x e) (y e)) :
    let k := fun e => min (x e / r) (I.card / m)
    Integrable k μ ∧
    (∫ e, k e ∂μ) ≤ min ((∫ e, x e ∂μ) / r) (I.card / m) ∧ ((∫ e, k e ∂μ) - (∫ e, y e ∂μ) / r) ∈
      Set.Icc 0 (noise m ((∫ e, x e ∂μ) / r)) := by
  intro k
  have ck : Continuous k := (cx.div_const _).min continuous_const
  refine ⟨int_of μ ck, ?_⟩
  rw [← integral_div, ← integral_div, ← integral_sub (int_of μ ck) (int_of μ (cy.div_const _))]
  refine ⟨le_min (integral_mono (int_of μ ck) (int_of μ (cx.div_const _))
    (fun _ => min_le_left _ _)) ?_, integral_nonneg (fun e => (h e).1), ?_⟩
  · exact (integral_mono (int_of μ ck) (integrable_const _)
      (fun _ => min_le_right _ _)).trans (by simp)
  · apply disk_avg μ hm (cx.div_const _) (ck.sub (cy.div_const _))
    exact fun e => sq_image hm (hx e) (h e).1 (h e).2

end OAI.NumberTheory.Langlands.Transverse
