module

public import OAI.NumberTheory.Langlands.UpperRam
public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Extensions with Herbrand compatibility
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace UpperRam
open WeilDegree MeasureTheory Set Topology
open scoped ENNReal
variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W'] [UpperRam W']

/-- Relative index in the upper group. -/
def ramIndex (f : W' →ₜ* W) (r : ℝ) : ℕ :=
  f.toMonoidHom.range.relIndex (ram r)

/-- A map like restriction of local Weil groups, respecting upper
filtrations via a change of parameter `g` (Herbrand ψ). Ramification
index `e`, different exponent `δ`. -/
structure Extension (f : W' →ₜ* W) (g : ℝ ≃o ℝ) (e δ : ℕ) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  compatible : Compatible f.toMonoidHom
  zero : g 0 = 0
  comap_ram (r : ℝ) : (ram r).comap f.toMonoidHom = ram (g r)
  ramIndex_zero : ramIndex f 0 = e
  index : f.toMonoidHom.range.index = e * compatible.d

  e_pos : 0 < e
  map_symm :
    (volume.restrict (Ioi (0:ℝ))).map g.symm =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun r => (e : ℝ≥0∞) / (ramIndex f r))
  different :
    (e : ℝ) * (∫ r in Ioi (0:ℝ), 1 - (ramIndex f r : ℝ)⁻¹) =
      δ + 1 - e

namespace Extension
open Filter

variable {f : W' →ₜ* W} {g : ℝ ≃o ℝ} {e δ : ℕ} (h : Extension f g e δ)

include h

lemma finiteIndex : f.toMonoidHom.range.FiniteIndex :=
  ⟨by rw [h.index]; exact (mul_pos h.e_pos h.compatible.d_pos).ne'⟩

lemma ramIndex_pos (r) : 0 < ramIndex f r := by
  have := h.finiteIndex
  apply Nat.pos_of_ne_zero
  exact Subgroup.FiniteIndex.index_ne_zero

lemma antitone_ramIndex : Antitone (ramIndex f) := fun _ _ he =>
  Subgroup.relIndex_le_of_le_right (antitone he) (h.ramIndex_pos _).ne'

lemma measurable_ramIndex : Measurable (ramIndex f) :=
  h.antitone_ramIndex.measurable

lemma eventually_ramIndex : ∀ᶠ r in atTop, ramIndex f r = 1 := by
  filter_upwards [eventually_ram_subset W (h.isOpenEmbedding.isOpen_range.mem_nhds ⟨1,map_one f⟩)]
    with r hr
  exact Subgroup.relIndex_eq_one.mpr hr

lemma integrable_different :
    IntegrableOn (fun r => 1 - (ramIndex f r : ℝ)⁻¹) (Ioi (0:ℝ)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h.eventually_ramIndex
  let μ := volume.restrict (Ioi (0:ℝ))
  have : IsFiniteMeasure (μ.restrict (Iio a)) := by
    rw [isFiniteMeasure_restrict, Measure.restrict_apply measurableSet_Iio, inter_comm]
    rw [show Ioi 0 ∩ Iio a = Ioo _ _ from rfl, Real.volume_Ioo]
    simp
  rw [IntegrableOn, ← integrableOn_iff_integrable_of_support_subset (s := Iio a)]
  · have := h.measurable_ramIndex
    apply Integrable.of_bound (μ := μ.restrict (Iio a)) _ 1
    · refine .of_forall fun r => ?_
      have hp : 1 ≤ (ramIndex f r : ℝ) := by exact_mod_cast h.ramIndex_pos r
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp))]
      exact sub_le_self _ (by positivity)
    · exact (measurable_const.sub ((measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp this).inv).aestronglyMeasurable
  · intro r hr
    by_contra hn
    exact hr (by simp [ha r (le_of_not_gt hn)])

lemma different_enn :
    e * ((1 - (e : ℝ≥0∞)⁻¹) +
      ∫⁻ r in Ioi (0:ℝ), 1 - (ramIndex f r : ℝ≥0∞)⁻¹) = δ := by
  have hp (n : ℕ) (hn : 0 < n) : 0 ≤ 1 - (n : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hn))
  have he : (e : ℝ) * ((1 - (e : ℝ)⁻¹) +
      ∫ r in Ioi (0:ℝ), 1 - (ramIndex f r : ℝ)⁻¹) = δ := by
    have h0 : (e : ℝ) ≠ 0 := by exact_mod_cast h.e_pos.ne'
    rw [mul_add, h.different, mul_sub, mul_inv_cancel₀ h0]
    ring
  have hc (n : ℕ) (hn : 0 < n) :
      ENNReal.ofReal (1 - (n : ℝ)⁻¹) = 1 - (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  rw [← ENNReal.ofReal_natCast δ, ← he, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (hp _ h.e_pos) (integral_nonneg fun _ => hp _ (h.ramIndex_pos _)),
    ofReal_integral_eq_lintegral_ofReal h.integrable_different
      (.of_forall fun _ => hp _ (h.ramIndex_pos _)),
    hc _ h.e_pos, ENNReal.ofReal_natCast]
  simp only [hc _ (h.ramIndex_pos _)]

private lemma meas_density :
    Measurable (fun r => (e : ℝ≥0∞) / ramIndex f r) :=
  measurable_const.div ((measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp
    h.measurable_ramIndex)

private lemma fin_density (r) : (e : ℝ≥0∞) / ramIndex f r < ∞ :=
  ENNReal.div_lt_top (by simp) (by exact_mod_cast (h.ramIndex_pos _).ne')

lemma lintegral_change (u : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), u r) =
    ∫⁻ r in Ioi (0:ℝ), ((e : ℝ≥0∞) / ramIndex f r) * u (g r) := by
  have hm : MeasurableEmbedding g.symm := g.symm.toHomeomorph.measurableEmbedding
  have H := hm.lintegral_map (μ := volume.restrict (Ioi (0:ℝ))) (u ∘ g)
  rw [h.map_symm, lintegral_withDensity_eq_lintegral_mul_non_measurable _ h.meas_density
    (.of_forall h.fin_density)] at H
  simpa using H.symm

lemma integral_change (u : ℝ → ℝ) :
    (∫ r in Ioi (0:ℝ), u r) =
    ∫ r in Ioi (0:ℝ), ((e : ℝ) / ramIndex f r) * u (g r) := by
  have hm : MeasurableEmbedding g.symm := g.symm.toHomeomorph.measurableEmbedding
  have H := hm.integral_map (μ := volume.restrict (Ioi (0:ℝ))) (u ∘ g)
  rw [h.map_symm, integral_withDensity_eq_integral_toReal_smul h.meas_density
    (.of_forall h.fin_density)] at H
  simpa using H.symm
