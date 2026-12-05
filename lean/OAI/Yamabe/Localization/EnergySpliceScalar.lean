module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace OAI

/-!
# Splicing calculation

Here we combine two pointwise estimates (AK and WB) to get the inequalities to
be integrated later. No geometry in this file.

* Constants: `a` is the small AK gain (also radius/torsion tolerance), `A` the large AK
  cost; `w`, `W` the WB counterparts; `J` controls slip from differentiating a cutoff
  times a current.
* `b` is the exceptional marker (small integral), `r` the ramp marker, `χ` the cutoff
  (one on the AK core). `δ = exp (-t)`.
* `s`, `h`: squared norms of positive curvature, on B respectively H = {A,C,D}.
* `k`: kinetic energy. `v`: ordinary cost (spinor fourth power plus total positive curvature
  norm squared) on the WB region.
* `g`, `l`: distances to the regular orbit resp. union of three orbits (needed in AK only).
* `d0 d1 d2`: current derivatives. `c0 c1 c2`: derivatives after multiplying the currents by χ.
  Their integrals vanish.
-/

set_option autoImplicit false

noncomputable section

namespace Yamabe.Localization.Energy.Splice

public section

/-- Current Leibniz, with the wedge norm controlled by `J√k`, actually zero where the
marker is small since the cutoff is locally constant there. -/
structure CurrentProductRule (J b χ k d c : ℝ) : Prop where
  le : |c - χ * d| ≤ J * Real.sqrt k
  clear : b < 1 → c = χ * d

/-- AK bounds on χ ≠ 0. When b < 1, χ=1 and the primary error improves:
either torsion small, or on the ramp one gets zero error inside the tube. -/
structure CalibratedEstimates (a A δ b r χ k l g s h d1 d2 : ℝ) : Prop where
  primary : a * (k + l ^ 2) + s ≤ 1 + d1 + A
  clear : b < 1 → χ = 1 ∧ (
    a * (k + l ^ 2) + s ≤ 1 + d1 + δ * g ^ 2 ∨
      (r = 1 ∧ (g ≤ a → a * (k + l ^ 2) + s ≤ 1 + d1)))
  secondary : h ≤ 2 + d2 + A * (k + g ^ 2)

/-- Inputs for the scalar calculation. -/
structure LocalBounds (a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2 : ℝ) : Prop where
  δ_nonneg : 0 ≤ δ
  b_nonneg : 0 ≤ b
  r_nonneg : 0 ≤ r
  χ_nonneg : 0 ≤ χ
  χ_le : χ ≤ 1
  k_nonneg : 0 ≤ k
  v_nonneg : 0 ≤ v
  h_le : h ≤ v
  almostKahler : χ ≠ 0 → CalibratedEstimates a A δ b r χ k l g s h d1 d2
  weitzenbock : χ ≠ 1 → k + w * v + s ≤ d0 + W * b
  currentProductRule₀ : CurrentProductRule J b χ k d0 c0
  currentProductRule₁ : CurrentProductRule J b χ k d1 c1
  currentProductRule₂ : CurrentProductRule J b χ k d2 c2

/-- Desired splice inequalities with corrections. -/
structure SplicedBounds (L δ b χ act loss grd ramp s h d0 c0 c1 c2 : ℝ) : Prop where
  primary : (act + loss) / L + s ≤ χ + d0 + L * (b + δ * grd + ramp) + (c1 - c0)
  secondary : h ≤ 2 * χ + L * (act + grd + b) + c2

@[expose] def PointwiseEstimate (a A w W J ρ L : ℝ) : Prop :=
  ∀ {δ b r χ k v l g s h d0 d1 d2 c0 c1 c2 : ℝ},
    LocalBounds a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2 →
    SplicedBounds L δ b χ (k + (1 - χ) * v) (χ * l ^ 2) (χ * g ^ 2)
      (r * χ ^ 8 * max 0 (g - ρ)) s h d0 c0 c1 c2

end

section
variable {a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2 : ℝ}

private theorem young (J : ℝ) {m k : ℝ} (hm : 0 < m) (hk : 0 ≤ k) :
    J * Real.sqrt k ≤ (m / 4) * k + J ^ 2 / m := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  linear_combination (sq_nonneg (m / 2 * Real.sqrt k - J)) + m ^ 2 / 4 * Real.sq_sqrt hk

private theorem slip_estimate {d c m : ℝ}
    (hm : 0 < m) (hk : 0 ≤ k) (hb : 0 ≤ b) (sl : CurrentProductRule J b χ k d c) :
    |c - χ * d| ≤ (m / 4) * k + (J ^ 2 / m) * b := by
  rcases lt_or_ge b 1 with h | h
  · rw [sl.clear h, sub_self, abs_zero]
    positivity
  refine (sl.le.trans (young J hm hk)).trans
    (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) h))

private theorem weighted_almostKahler {ρ : ℝ}
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hρa : 2 * ρ ≤ a)
    (p : LocalBounds a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2) :
    χ * (a * (k + l ^ 2) + s) ≤ χ * (1 + d1) +
      A * b + δ * (χ * g ^ 2) + (A / ρ) * (r * χ ^ 8 * max 0 (g - ρ)) := by
  have xb := p.b_nonneg
  have xr := p.r_nonneg
  have xx := p.χ_nonneg
  have xd := p.δ_nonneg
  have ramp0 : 0 ≤ (A / ρ) * (r * χ ^ 8 * max 0 (g - ρ)) := by positivity
  have grd0 : 0 ≤ δ * (χ * g ^ 2) := by positivity
  have exc0 : 0 ≤ A * b := by positivity
  by_cases z : χ = 0
  · subst χ
    linear_combination exc0 + grd0 + ramp0
  have coarse := (p.almostKahler z).primary
  rcases le_or_gt 1 b with bb | bb
  · linear_combination χ * coarse + A * (p.χ_le.trans bb) + grd0 + ramp0
  obtain ⟨rfl, small | ⟨rfl, tube⟩⟩ := (p.almostKahler z).clear bb
  · linear_combination small + exc0 + ramp0
  rcases le_or_gt g a with ga | ga
  · linear_combination (tube ga) + exc0 + grd0 + ramp0
  · have ramp : A ≤ A / ρ * max 0 (g - ρ) := by
      have hmax : ρ ≤ max 0 (g - ρ) := le_max_of_le_right (by
        linear_combination hρa + ga.le)
      calc
        A = A / ρ * ρ := (div_mul_cancel₀ A hρ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
    linear_combination coarse + exc0 + grd0 + ramp

private theorem weighted_weitzenbock (hW : 0 ≤ W)
    (p : LocalBounds a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2) :
    (1 - χ) * (k + w * v + s) ≤ (1 - χ) * d0 + W * b := by
  have wb0 : 0 ≤ W * b := mul_nonneg hW p.b_nonneg
  by_cases z : χ = 1
  · rw [z, sub_self, zero_mul, zero_mul, zero_add]
    exact wb0
  have t := mul_le_mul_of_nonneg_left (p.weitzenbock z) (sub_nonneg.mpr p.χ_le)
  linear_combination t + (mul_nonneg p.χ_nonneg wb0)

private theorem primary {ρ m : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hρ : 0 < ρ) (hρa : 2 * ρ ≤ a)
    (hm : 0 < m) (ma : m ≤ a) (mw : m ≤ w) (mu : m ≤ 1)
    (p : LocalBounds a A w W J δ b r χ k v l g s h d0 d1 d2 c0 c1 c2) :
    (m / 2) * (k + (1 - χ) * v + χ * l ^ 2) + s ≤
      χ + d0 + ((A + W + 2 * (J ^ 2 / m)) * b +
        δ * (χ * g ^ 2) + (A / ρ) * (r * χ ^ 8 * max 0 (g - ρ))) + (c1 - c0) := by
  have ak := weighted_almostKahler hA hρ hρa p
  have wb := weighted_weitzenbock hW p
  have currentProductRule₀ := (abs_le.mp (slip_estimate hm p.k_nonneg p.b_nonneg p.currentProductRule₀)).2
  have currentProductRule₁ := (abs_le.mp (slip_estimate hm p.k_nonneg p.b_nonneg p.currentProductRule₁)).1
  have xx := p.χ_nonneg
  have yy := sub_nonneg.mpr p.χ_le
  have xk := p.k_nonneg
  have xv := p.v_nonneg
  have half : m / 2 ≤ m := half_le_self hm.le
  linear_combination ak + wb + currentProductRule₀ + currentProductRule₁ +
    (χ * k) * ma + ((1 - χ) * k) * mu +
    (χ * l ^ 2) * (half.trans ma) + ((1 - χ) * v) * (half.trans mw)

private theorem pointwise_estimate {ρ m L : ℝ}
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hρ : 0 < ρ) (hρa : 2 * ρ ≤ a)
    (hm : 0 < m) (ma : m ≤ a) (mw : m ≤ w) (mu : m ≤ 1)
    (base : 1 ≤ L) (gain : 2 / m ≤ L)
    (cost : A + W + 2 * (J ^ 2 / m) ≤ L)
    (ramp : A / ρ ≤ L) (kin : A + m / 4 ≤ L) :
    PointwiseEstimate a A w W J ρ L := by
  intro δ b r χ k v l g s h d0 d1 d2 c0 c1 c2 p
  have xx := p.χ_nonneg
  have yy := sub_nonneg.mpr p.χ_le
  have xk := p.k_nonneg
  have xv := p.v_nonneg
  have xd := p.δ_nonneg
  have xr := p.r_nonneg
  have xb := p.b_nonneg
  constructor
  · have cut : 1 / L ≤ m / 2 := by
      rw [div_le_div_iff₀ (zero_lt_one.trans_le base) (by norm_num)]
      linear_combination (div_le_iff₀ hm).mp gain
    linear_combination (primary hA hW hρ hρa hm ma mw mu p) +
      (k + (1 - χ) * v + χ * l ^ 2) * cut + b * cost +
      (δ * (χ * g ^ 2)) * base + (r * χ ^ 8 * max 0 (g - ρ)) * ramp
  · have ak : χ * h ≤ χ * (2 + d2 + A * (k + g ^ 2)) := by
      by_cases z : χ = 0
      · rw [z, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (p.almostKahler z).secondary xx
    have slip := (abs_le.mp (slip_estimate hm p.k_nonneg p.b_nonneg p.currentProductRule₂)).1
    have cost' : J ^ 2 / m ≤ L := by
      have hz : 0 ≤ J ^ 2 / m := by positivity
      linear_combination cost + hA + hW + hz
    have grd : A ≤ L := (le_add_of_nonneg_right (by positivity)).trans kin
    linear_combination ak + (1 - χ) * p.h_le + slip + b * cost' +
      (A * k) * p.χ_le + k * kin + ((1 - χ) * v) * base + (χ * g ^ 2) * grd

public theorem exists_pointwise_estimate (ha : 0 < a) (hA : 0 ≤ A) (hw : 0 < w)
    (hW : 0 ≤ W) (J : ℝ) : ∃ ρ > 0, ∃ L ≥ 1, PointwiseEstimate a A w W J ρ L := by
  let m := min a (min w 1)
  let ρ := a / 2
  let L := max 1 (max (max (2 / m) (A + W + 2 * (J ^ 2 / m)))
    (max (A / ρ) (A + m / 4)))
  have hm : 0 < m := by dsimp [m]; positivity
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have base : 1 ≤ L := le_max_left _ _
  have caps := le_refl L
  change max 1 _ ≤ L at caps
  simp only [max_le_iff] at caps
  exact ⟨ρ, hr, L, base, pointwise_estimate hA hW hr (by dsimp [ρ]; linear_combination) hm
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    base caps.2.1.1 caps.2.1.2 caps.2.2.1 caps.2.2.2⟩

end

/-! Integrate the splice estimates. -/

public section
open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

structure ZeroIntegralTerm (μ : Measure X) (c : X → ℝ) : Prop where
  integrable : Integrable c μ
  zero : ∫ x, c x ∂μ = 0

lemma integrated {L δ : ℝ} {μ : Measure X}
    {b χ act loss grd ramp s h d0 c0 c1 c2 : X → ℝ}
    (ia : Integrable act μ) (il : Integrable loss μ)
    (is' : Integrable s μ) (ih : Integrable h μ)
    (ix : Integrable χ μ) (id0 : Integrable d0 μ)
    (ib : Integrable b μ) (ig : Integrable grd μ) (ir : Integrable ramp μ)
    (h0 : ZeroIntegralTerm μ c0) (h1 : ZeroIntegralTerm μ c1) (h2 : ZeroIntegralTerm μ c2)
    (p : ∀ x, SplicedBounds L δ (b x) (χ x) (act x) (loss x) (grd x) (ramp x)
      (s x) (h x) (d0 x) (c0 x) (c1 x) (c2 x)) :
    (((∫ x, act x ∂μ) + (∫ x, loss x ∂μ)) / L + (∫ x, s x ∂μ)
      ≤ (∫ x, χ x ∂μ) + (∫ x, d0 x ∂μ) +
        L * ((∫ x, b x ∂μ) + δ * (∫ x, grd x ∂μ) + (∫ x, ramp x ∂μ))) ∧
    ((∫ x, h x ∂μ) ≤ 2 * (∫ x, χ x ∂μ) + L *
      ((∫ x, act x ∂μ) + (∫ x, grd x ∂μ) + (∫ x, b x ∂μ))) := by
  constructor
  · have i0 := h0.integrable
    have i1 := h1.integrable
    have H : (∫ x, (act x + loss x) / L + s x ∂μ) ≤
        ∫ x, χ x + d0 x + L * (b x + δ * grd x + ramp x) + (c1 x - c0 x) ∂μ :=
      integral_mono (by fun_prop) (by fun_prop) (fun x => (p x).primary)
    simpa (disch := fun_prop) only [integral_add, integral_sub, integral_div,
      integral_const_mul, h0.zero, h1.zero, sub_self, add_zero] using H
  · have H : (∫ x, h x ∂μ) ≤ ∫ x, 2 * χ x + L * (act x + grd x + b x) + c2 x ∂μ := by
      have := h2.integrable
      exact integral_mono ih (by fun_prop) (fun x => (p x).secondary)
    have := h2.integrable
    simpa (disch := fun_prop) only [integral_add, integral_const_mul, h2.zero, add_zero] using H

end

end Yamabe.Localization.Energy.Splice

end

end OAI
