module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# A positive functional on a space of tests, as a multiple of Haar
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open MeasureTheory MeasureTheory.Measure

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- A positive functional on complex tests invariant under right translation. We use
positivity of the real part on complex functions with nonnegative real part, and ask
it to detect strictly the case with positivity at the identity. -/
structure RightIntegral (L : (H → ℂ) → ℂ) : Prop where
  add {f g} : Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    L (f + g) = L f + L g
  smul {f} : Continuous f → HasCompactSupport f → ∀ c : ℂ, L (c • f) = c * L f
  mono {f g} : Continuous f → HasCompactSupport f → Continuous g → HasCompactSupport g →
    (∀ h, (f h).re ≤ (g h).re) → (L f).re ≤ (L g).re
  pos {f} : Continuous f → HasCompactSupport f → (∀ h, 0 ≤ (f h).re) → 0 < (f 1).re → 0 < (L f).re
  right {f} : Continuous f → HasCompactSupport f → ∀ a, L (fun h ↦ f (h * a)) = L f

variable [T2Space H] [LocallyCompactSpace H]

open scoped CompactlySupported

lemma RightIntegral.measure {L : (H → ℂ) → ℂ} (hL : RightIntegral L) :
    ∃ ν : Measure H, IsFiniteMeasureOnCompacts ν ∧ ν.IsMulRightInvariant ∧
      ∀ f : H → ℂ, Continuous f → HasCompactSupport f → (L f).re = ∫ x, (f x).re ∂ν := by
  let C (f : H →C_c ℝ) (x) := (f x : ℂ)
  have hc (f) : Continuous (C f) := Complex.continuous_ofReal.comp f.continuous
  have hs (f) : HasCompactSupport (C f) := f.hasCompactSupport.comp_left Complex.ofReal_zero
  let Λ : (H →C_c ℝ) →ₚ[ℝ] ℝ := {
    toFun f := (L (C f)).re
    map_add' f g := by
      rw [show C (f + g) = C f + C g from funext fun _ ↦ Complex.ofReal_add ..,
        hL.add (hc f) (hs f) (hc g) (hs g), Complex.add_re]
    map_smul' c f := by
      rw [show C (c • f) = (c : ℂ) • C f from funext fun _ ↦ Complex.ofReal_mul ..,
        hL.smul (hc f) (hs f)]
      simp
    monotone' := fun f g h ↦ hL.mono (hc f) (hs f) (hc g) (hs g) h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ⟨fun a ↦ ?_⟩, fun f hf hcf ↦ ?_⟩
  · change map (Homeomorph.mulRight a) _ = _
    have := Regular.map (μ := RealRMK.rieszMeasure Λ) (Homeomorph.mulRight a)
    refine ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let g : H →C_c ℝ := ⟨⟨_, f.continuous.comp (Homeomorph.mulRight a).continuous⟩,
      f.hasCompactSupport.comp_homeomorph _⟩
    rw [integral_map (Homeomorph.mulRight a).measurable.aemeasurable
      (show Continuous f from f.continuous).aestronglyMeasurable]
    change (∫ x, g x ∂RealRMK.rieszMeasure Λ) = _
    rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
    exact congrArg Complex.re (hL.right (hc f) (hs f) a)
  · let g : H →C_c ℝ := ⟨⟨_, Complex.continuous_re.comp hf⟩, hcf.comp_left (g := Complex.re) rfl⟩
    change _ = ∫ x, g x ∂_
    rw [RealRMK.integral_rieszMeasure]
    exact le_antisymm (hL.mono hf hcf (hc g) (hs g) (fun _ ↦ le_rfl))
      (hL.mono (hc g) (hs g) hf hcf (fun _ ↦ le_rfl))

omit [T2Space H] [LocallyCompactSpace H] in
lemma read_inv (f : H → ℝ) (hf : Continuous f) (ν : Measure H) :
    ∫ x, f x⁻¹ ∂ν.inv = ∫ x, f x ∂ν := by
  have hg : Continuous (fun x ↦ f x⁻¹) := hf.comp continuous_inv
  simp only [Measure.inv, integral_map measurable_inv.aemeasurable hg.aestronglyMeasurable, inv_inv]

lemma RightIntegral.real {L : (H → ℂ) → ℂ} (hL : RightIntegral L)
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H → ℂ, Continuous f → HasCompactSupport f →
      (L f).re = c * ∫ x, (f x).re ∂μ := by
  obtain ⟨ν, hs, hr, hν⟩ := hL.measure
  have : μ.inv.IsHaarMeasure := .mk
  obtain ⟨c, hc⟩ :=
    exists_integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport ν.inv μ.inv
  refine ⟨c, c.coe_nonneg, fun f hf hsf ↦ ?_⟩
  let g (x) := (f x).re
  have hg : Continuous g := Complex.continuous_re.comp hf
  have hsg : HasCompactSupport g := hsf.comp_left (g := Complex.re) rfl
  rw [hν f hf hsf]
  change (∫ x, g x ∂ν) = _ * ∫ x, g x ∂μ
  rw [← read_inv _ hg, hc (fun x ↦ g x⁻¹) (hg.comp continuous_inv)
    (hsg.comp_homeomorph (Homeomorph.inv H)), integral_smul_nnreal_measure, read_inv _ hg]
  rfl

theorem RightIntegral.unique {L : (H → ℂ) → ℂ} (hL : RightIntegral L)
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : H → ℂ, Continuous f → HasCompactSupport f →
      L f = c * ∫ x, f x ∂μ := by
  obtain ⟨c, hc, hre⟩ := hL.real μ
  refine ⟨c, hc.lt_of_ne ?_, fun f hf hs ↦ ?_⟩
  · obtain ⟨f, hs, hn, hp⟩ := exists_continuous_nonneg_pos (1 : H)
    have h : Continuous (fun x ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp f.continuous
    have hh := hs.comp_left Complex.ofReal_zero
    have hx := hL.pos h hh (fun x ↦ hn x) ((hn 1).lt_of_ne hp.symm)
    intro e
    rw [hre _ h hh, ← e, zero_mul] at hx
    exact lt_irrefl _ hx
  · have hi := hre ((-Complex.I) • f) (continuous_const.smul hf)
      (hs.comp_left (g := fun z : ℂ ↦ -Complex.I • z) (smul_zero _))
    rw [hL.smul hf hs] at hi
    have int : Integrable f μ := hf.integrable_of_hasCompactSupport hs
    have im : (∫ x, (f x).im ∂μ) = (∫ x, f x ∂μ).im := integral_im int
    apply Complex.ext
    · rw [hre f hf hs, Complex.re_ofReal_mul]
      exact congrArg (c * ·) (integral_re int)
    · simpa [im] using hi

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
