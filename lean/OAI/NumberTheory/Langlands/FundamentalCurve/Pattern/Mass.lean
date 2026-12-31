module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Guard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Operations

/-! Haar mass of a pattern. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pattern

open _root_.MeasureTheory TimeGroup
open scoped NNReal

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K]
local notation "Z" => TimeGroup K
variable {a b c : Pattern (TimeGroup K)}

/-- Haar mass. -/
def mass (a : Pattern Z) : ℝ :=
  ∫ x, a x ∂(kappa K)

theorem mass_nonneg (a : Pattern Z) : 0 ≤ a.mass :=
  integral_nonneg a.nonneg

@[simp] theorem mass_zero : mass (0 : Pattern Z) = 0 :=
  integral_zero _ _

theorem mass_add (a b : Pattern Z) : (a + b).mass = a.mass + b.mass :=
  integral_add a.integrable b.integrable

theorem mass_smul (r : ℝ≥0) (a : Pattern Z) : (r • a).mass = r * a.mass :=
  integral_const_mul _ _

theorem mass_mono (h : ∀ x, a x ≤ b x) : a.mass ≤ b.mass :=
  integral_mono a.integrable b.integrable h

theorem IsCutoff.mass_pos (h : a.IsCutoff) (ha : a ≠ 0) : 0 < a.mass := by
  obtain ⟨x, hx⟩ := h.exists_pos ha
  exact integral_pos_of_integrable_nonneg_nonzero h.continuous a.integrable a.nonneg hx.ne'

theorem mass_shift (a : Pattern Z) (x y) : (a.shift x y).mass = scale x * a.mass := by
  simp only [mass, shift_apply, div_eq_mul_inv]
  rw [integral_const_mul, integral_mul_left_eq_self (fun z => a (z * y⁻¹)) x,
      integral_mul_right_eq_self]

theorem Envelope.mass_lt (h : a.Envelope b) (hb : b ≠ 0) : a.mass < b.mass := by
  have hh : ((1 : ℝ≥0) • a).Envelope b := by simpa
  obtain ⟨t, ht, k⟩ := hh.exists_gt_smul
  by_contra! hn
  have hm := mass_mono k.le.2
  rw [mass_smul] at hm
  exact (lt_mul_of_one_lt_left ((h.cutoff.mass_pos hb).trans_le hn)
    (show (1 : ℝ) < t from ht)).not_ge (hm.trans hn)

theorem Guard.mass_lt (h : Guard a b c) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c.IsCutoff) : a.mass < c.mass := by
  obtain ⟨y, hy⟩ := carrier_nonempty.mpr hb
  have e : a.Envelope (c.shift 1 y⁻¹) := by
    refine ⟨hc.shift _ _, fun x hx => ?_⟩
    simpa [div_eq_mul_inv] using h.left hx hy
  simpa [mass_shift] using e.mass_lt (e.ne_zero ha)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pattern
