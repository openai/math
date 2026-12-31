module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Meter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Band
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Localized readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open TimeGroup _root_.MeasureTheory

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {E F : Set (TimeGroup G)}
variable {w : ℝ} {U V : (r.S B w).Cut}

lemma mask_outside (B w) : r.mask B w (band B)ᶜ = ⊥ := by
  rw [r.mask_eq B w (meas_band B).compl]
  simp only [compl_compl, crop_band le_rfl rfl, h.facet_profile]

lemma mask_band (B w) : r.mask B w (band B) = ⊤ := by
  simpa [h.mask_outside] using (h.mask_compl B w (meas_band B)).sup_eq_top

lemma dial_band (x : r.Splits B w U) : ∀ᵐ z ∂(r.dial B w U), z ∈ band B := by
  exact (ae_iff.mpr (by
    change (r.dial B w U) (band B)ᶜ = 0
    rw [h.reads x _ (meas_band B).compl, h.mask_outside, inf_bot_eq,
      Sb.rk_bot, ENNReal.ofReal_zero]))

lemma integrable (x : r.Splits B w U) : Integrable scale (r.dial B w U) := by
  have := h.finite_dial x
  refine (integrable_const B.band.upper).mono' continuous_scale.aestronglyMeasurable ?_
  filter_upwards [h.dial_band x] with z hz
  simpa [Real.norm_of_nonneg (scale_pos z).le] using (scale_bounds hz).2

lemma metered (x : r.Splits B w U) : r.Metered B w U :=
  ⟨h.reads x, h.mass x, h.dial_le x (h.splits_top B w) le_top, h.integrable x⟩

/-- If the dial interval is supported on E, bound its moment (with
either sign) using only scales attained on E. -/
lemma bound_local (x : r.Splits B w U) (y : r.Splits B w V) (le : U ≤ V)
    (e : MeasurableSet E) (loc : U ⊓ r.mask B w Eᶜ = V ⊓ r.mask B w Eᶜ)
    {c k : ℝ} (bd : ∀ z ∈ E, c ≤ scale z * k) :
    (rk V - rk U) * c ≤ (r.M B w V - r.M B w U) * k := by
  have := h.finite_dial x
  have := h.finite_dial y
  let μ := r.dial B w V - r.dial B w U
  have d := h.dial_le x y le
  have ae : ∀ᵐ z ∂μ, z ∈ E := by
    apply ae_iff.mpr
    change (r.dial B w V - r.dial B w U) Eᶜ = 0
    rw [Measure.sub_apply e.compl d, h.reads y _ e.compl, h.reads x _ e.compl, loc, tsub_self]
  have i : Integrable scale μ := (h.integrable y).mono_measure Measure.sub_le
  have t := integral_mono_ae (integrable_const c) (i.mul_const k) (ae.mono bd)
  have m : (∫ z, scale z ∂μ) = r.M B w V - r.M B w U := by
    rw [M, M, eq_sub_iff_add_eq, ← integral_add_measure i (h.integrable x),
      Measure.sub_add_cancel_of_le d]
  rwa [integral_const, smul_eq_mul, Measure.real, Measure.sub_apply .univ d,
    ENNReal.toReal_sub_of_le (d _) (measure_ne_top _ _),
    h.mass x, h.mass y, ENNReal.toReal_ofReal (rk_nonneg _),
    ENNReal.toReal_ofReal (rk_nonneg _), integral_mul_const, m] at t

lemma bounds (x : r.Splits B w U) :
    rk U * B.band.lower ≤ r.M B w U ∧ r.M B w U ≤ rk U * B.band.upper := by
  have q {c k} (bd : ∀ z ∈ band (G := G) B, c ≤ scale z * k) :
      rk U * c ≤ r.M B w U * k := by
    have y : r.Splits B w ⊥ := fun _ _ => by simp
    simpa only [Sb.rk_bot, h.bot_M, sub_zero] using h.bound_local y x bot_le (meas_band _)
      (by rw [h.mask_outside, inf_bot_eq, inf_bot_eq]) bd
  constructor
  · rw [← mul_one (r.M B w U)]
    apply q; simpa only [mul_one] using fun z hz => (scale_bounds hz).1
  · rw [← neg_le_neg_iff, ← mul_neg, ← mul_neg_one (r.M B w U)]
    apply q; simpa only [mul_neg_one, neg_le_neg_iff] using fun z hz => (scale_bounds hz).2

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
