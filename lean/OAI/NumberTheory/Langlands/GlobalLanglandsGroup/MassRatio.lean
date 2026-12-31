module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Mass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extracting a mass gap

General lemma deducing arbitrary ratios of two weighted L² energies once

* the first wave has a Dirichlet-type lower bound on bands `x ≈ -(r+1)i`;
* the second is controlled at scale `x = ri`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open MeasureTheory Filter Topology
open scoped ENNReal

local notation "E" x:max => ENNReal.ofReal (Real.exp x)

variable {G A : Type} [MeasurableSpace G] [MeasurableSpace A]
    (μ : Measure G) (ν : Measure A) [SFinite μ] [SFinite ν]

private lemma mass_lower (a : ℕ → A → ℝ → G → ℂ) (s : Finset ℕ) (Z : Set A)
    (ha : ∀ k ∈ s, Measurable fun w : A × ℝ × G ↦ a k w.1 w.2.1 w.2.2)
    {c : ℝ≥0∞} {B : Set G} (hB : MeasurableSet B)
    {p : ℝ} (hp : p ≤ 0) (t : ℝ)
    (h : ∀ x ∈ Set.Icc (t-1) t, ∀ g ∈ B,
      c ≤ ∑ k ∈ s, ∫⁻ z in Z, ‖a k z x g‖ₑ ^ 2 ∂ν) :
    c * E (p*t) * μ B ≤ ∑ k ∈ s, ∫⁻ z in Z, mass μ (a k z) p ∂ν := by
  let F (k : ℕ) (w : ℝ × G) (z : A) := ‖a k z w.1 w.2‖ₑ ^ 2 * E (p*w.1)
  have hF k (hk : k ∈ s) : Measurable (Function.uncurry (F k)) :=
    (((ha k hk).comp measurable_swap).enorm.pow_const 2).mul
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.comp measurable_fst))))
  calc
    _ = ∫⁻ (_ : ℝ × G) in Set.Icc (t-1) t ×ˢ B, c * E (p*t) ∂(volume.prod μ) := by
      simp
    _ ≤ ∫⁻ w, ∑ k ∈ s, ∫⁻ z in Z, F k w z ∂ν ∂(volume.prod μ) := by
      refine le_trans (setLIntegral_mono' (measurableSet_Icc.prod hB) ?_)
        (setLIntegral_le_lintegral _ _)
      intro w hw
      simp_rw [F, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← Finset.sum_mul]
      exact mul_le_mul' (h _ hw.1 _ hw.2)
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hw.1.2 hp)))
    _ = _ := by
      rw [lintegral_finsetSum _ (fun k hk ↦ (hF k hk).lintegral_prod_right)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [lintegral_lintegral_swap (hF k hk).aemeasurable]
      refine lintegral_congr fun z ↦ lintegral_prod _ ?_
      exact ((hF k hk).comp (measurable_id.prodMk measurable_const)).aemeasurable

private lemma exponent_le {α β : ℝ} {c d : ℝ≥0∞} (hc : c ≠ 0) (hd : d ≠ ⊤) {N : ℕ}
    (hN : 2 ≤ N)
    (h : ∀ᶠ i : ℕ in atTop, c * E (α*i) ≤ d * ↑(N^i : ℕ) * E (β*i)) :
    α ≤ Real.log N + β := by
  let γ := Real.log N + β
  change α ≤ γ
  by_contra! hα
  have he : Tendsto (fun i : ℕ ↦ c * E ((α-γ)*i)) atTop (𝓝 ⊤) := by
    rw [← ENNReal.mul_top hc]
    refine ENNReal.Tendsto.const_mul ?_ (.inl ENNReal.top_ne_zero)
    exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hα)))
  obtain ⟨i, hi, hlt⟩ := (h.and (he.eventually (lt_mem_nhds (lt_top_iff_ne_top.mpr hd)))).exists
  refine not_lt_of_ge ?_ hlt
  apply (ENNReal.mul_le_mul_iff_left (c := E (γ*i)) (by positivity)
    ENNReal.ofReal_ne_top).mp
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, sub_mul,
    sub_add_cancel]
  refine hi.trans_eq ?_
  rw [show γ = Real.log N + β from rfl, add_mul, Real.exp_add,
    ENNReal.ofReal_mul (by positivity), mul_comm (Real.log N) (i:ℝ), Real.exp_nat_mul,
    Real.exp_log (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, mul_assoc]

lemma mass_ratio {Z : Set A} (hz : MeasurableSet Z) (hz' : ν Z ≠ ⊤)
    {B : Set G} (hB : MeasurableSet B) (hB' : μ B ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) (r : ℝ)
    (a a' : ℕ → ℕ → A → ℝ → G → ℂ)
    (ha : ∀ i, ∀ k ∈ Finset.Icc 1 (N^i),
      Measurable fun w : A × ℝ × G ↦ a i k w.1 w.2.1 w.2.2)
    {c : ℝ≥0∞} (hc : c ≠ 0)
    (hl : ∀ᶠ i : ℕ in atTop, ∀ x ∈ Set.Icc (-(r+1)*i-1) (-(r+1)*i), ∀ g ∈ B,
      c ≤ ∑ k ∈ Finset.Icc 1 (N^i), ∫⁻ z in Z, ‖a i k z x g‖ₑ ^ 2 ∂ν)
    (hu : ∀ᶠ p : ℝ in atTop, ∃ d : ℝ≥0∞, d ≠ ⊤ ∧ ∀ i, ∀ k ∈ Finset.Icc 1 (N^i), ∀ z ∈ Z,
      mass μ (a' i k z) p ≤ d * E (p * (r*i))) :
    ∀ᶠ b : ℝ in atTop, ∀ C : ℝ≥0∞, C ≠ ⊤ →
      ∃ i, ∃ k ∈ Finset.Icc 1 (N^i), ∃ z ∈ Z,
        C * mass μ (a' i k z) (1+2*b) < mass μ (a i k z) (1-2*b) := by
  have ht : Tendsto (fun b : ℝ ↦ 1+2*b) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually hu, eventually_ge_atTop 1,
    eventually_gt_atTop (r + (Real.log N + 1) / 2)] with b hb hb1 hb2 C hC
  obtain ⟨d, hd, hb⟩ := hb
  by_contra! h
  have hgap : Real.log N + (1+2*b)*r < (1-2*b)*(-(r+1)) := by linarith
  refine hgap.not_ge (exponent_le (c := c * μ B) (d := C * d * ν Z)
    (by simp [hc, hB']) (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hd) hz') hN ?_)
  filter_upwards [hl] with i hi
  rw [mul_right_comm c, mul_assoc (1 - 2*b)]
  refine (mass_lower μ ν _ _ Z (ha i) hB (by linarith) _ hi).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 (N^i),
          ∫⁻ (_ : A) in Z, C * (d * E ((1+2*b) * (r*i))) ∂ν :=
      Finset.sum_le_sum fun k hk ↦ setLIntegral_mono' hz fun z hz0 ↦
        (h i k hk z hz0).trans (mul_le_mul_right (hb i k hk z hz0) _)
    _ = _ := by
      rw [setLIntegral_const, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, ← mul_assoc (1+2*b)]
      ac_rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
