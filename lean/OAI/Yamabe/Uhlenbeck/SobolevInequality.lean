module

public import OAI.Yamabe.Uhlenbeck.LpIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

namespace OAI

/-!
# Scalar GNS on ℝ⁴ for fields with smooth magnitude squared
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : E4 → E} {g : E4 → F} {C : ℝ} {s : Set E4}

@[expose] def smoothMag (f : E4 → E) (ε : ℝ) (x : E4) : ℝ :=
  Real.sqrt (‖f x‖ ^ 2 + ε ^ 2) - ε

lemma smoothMag_contDiffOn (hf : ContDiffOn ℝ 1 (fun x => ‖f x‖ ^ 2) s)
    {ε : ℝ} (he : 0 < ε) : ContDiffOn ℝ 1 (smoothMag f ε) s :=
  ((hf.add contDiffOn_const).sqrt (by intro x hx; dsimp; positivity)).sub contDiffOn_const

lemma norm_le_smoothMag (f : E4 → E) (ε : ℝ) (x : E4) :
    ‖f x‖ ≤ smoothMag f ε x + ε := by
  rw [smoothMag, sub_add_cancel]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma norm_smoothMag_le (f : E4 → E) {ε : ℝ} (he : 0 ≤ ε) (x : E4) :
    ‖smoothMag f ε x‖ ≤ ‖f x‖ := by
  have lo : ε ≤ Real.sqrt (‖f x‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  rw [smoothMag, Real.norm_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg (f x)) he]⟩

lemma smoothMag_deriv {x : E4} {ε : ℝ} (he : 0 < ε)
    (hf : ContDiffAt ℝ 1 (fun y => ‖f y‖ ^ 2) x)
    (hD : ‖fderiv ℝ (fun y => ‖f y‖ ^ 2) x‖ ≤ ‖f x‖ * ‖g x‖) :
    ‖fderiv ℝ (smoothMag f ε) x‖ ≤ ‖g x‖ := by
  have h := (((hf.differentiableAt one_ne_zero).hasFDerivAt.add_const (ε ^ 2)).sqrt
    (by dsimp; positivity)).sub_const ε
  unfold smoothMag
  rw [h.fderiv, norm_smul, Real.norm_of_nonneg (by positivity),
    one_div, inv_mul_le_iff₀ (by positivity)]

  refine hD.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hl : ‖f x‖ ≤ Real.sqrt (‖f x‖ ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  linarith [norm_nonneg (f x)]

/-- A (strictly) positive GNS constant on ℝ⁴. -/
def gnsConst : ℝ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E4) 2 : ℝ) + 1

lemma gnsConst_pos : 0 < gnsConst := by unfold gnsConst; positivity
lemma gnsConst_nonneg : 0 ≤ gnsConst := gnsConst_pos.le

lemma gns_scalar {u : E4 → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hd : LpBound volume 2 (fderiv ℝ u) C) :
    LpBound volume 4 u (gnsConst * C) := by
  apply LpBound.of_eLpNorm hu.continuous.aestronglyMeasurable
    (mul_nonneg gnsConst_nonneg hd.nonneg)
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hu hc (p := 2) (p' := 4)
    (by norm_num) (by simp) (by norm_num)
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h
  rw [ENNReal.ofReal_mul gnsConst_nonneg]
  refine h.trans (mul_le_mul' ?_ (hd.eLpNorm_le (hu.continuous_fderiv (by simp)).aestronglyMeasurable))
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

lemma gns (hf : ContDiff ℝ 1 (fun x => ‖f x‖ ^ 2)) (hc : HasCompactSupport f)
    (hD : ∀ x, ‖fderiv ℝ (fun y => ‖f y‖ ^ 2) x‖ ≤ ‖f x‖ * ‖g x‖)
    (hg : LpBound volume 2 g C) :
    LpBound volume 4 f (gnsConst * C) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he n : 0 < ε n := by unfold ε; positivity
  apply LpBound.of_tendsto (seq := fun n => smoothMag f (ε n)) (by norm_num)
  · intro n
    apply gns_scalar
    · exact contDiffOn_univ.mp (smoothMag_contDiffOn hf.contDiffOn (he n))
    · apply hc.mono
      intro x hx heq
      apply hx
      simpa [heq] using norm_smoothMag_le f (he n).le x
    · exact hg.mono fun x => smoothMag_deriv (he n) hf.contDiffAt (hD x)
  · apply Eventually.of_forall
    intro x
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (((tendsto_const_nhds (x := ‖f x‖ ^ 2)).add (hε.pow 2)).sqrt.sub hε).norm
    rw [zero_pow (by decide), add_zero, sub_zero, Real.sqrt_sq (norm_nonneg _), norm_norm] at h
    exact h

lemma gns_on (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 (fun x => ‖f x‖ ^ 2) s)
    (hc : ∃ K, IsCompact K ∧ K ⊆ s ∧ ∀ x ∈ s, x ∉ K → f x = 0)
    (hD : ∀ x ∈ s, ‖fderiv ℝ (fun y => ‖f y‖ ^ 2) x‖ ≤ ‖f x‖ * ‖g x‖)
    (hg : LpBound (volume.restrict s) 2 g C) :
    LpBound (volume.restrict s) 4 f (gnsConst * C) := by
  obtain ⟨K, hk, hks, hz⟩ := hc
  have off {x} (hx : x ∉ K) : s.indicator f x = 0 :=
    indicator_apply_eq_zero.mpr fun h => hz x h hx
  let u := fun x => ‖s.indicator f x‖ ^ 2
  have hin {x} (hx : x ∈ s) : u =ᶠ[𝓝 x] fun y => ‖f y‖ ^ 2 := by
    filter_upwards [hs.mem_nhds hx] with y hy
    simp [u, hy]
  have hout {x} (hx : x ∉ s) : u =ᶠ[𝓝 x] fun _ => 0 := by
    have : x ∈ Kᶜ := fun h => hx (hks h)
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds this] with y hy
    simp [u, off hy]

  have h : LpBound volume 4 (s.indicator f) (gnsConst * C) := by
    apply gns _ _ _ (hg.indicator hs.measurableSet)
    · rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ s
      · exact (hf.contDiffAt (hs.mem_nhds hx)).congr_of_eventuallyEq (hin hx)
      · exact contDiffAt_const.congr_of_eventuallyEq (hout hx)
    · exact HasCompactSupport.of_support_subset_isCompact hk
        (fun x hx => by_contra fun h => hx (off h))
    · intro x
      change ‖fderiv ℝ u x‖ ≤ _
      by_cases hx : x ∈ s
      · rw [(hin hx).fderiv_eq, indicator_of_mem hx, indicator_of_mem hx]
        exact hD x hx
      · rw [(hout hx).fderiv_eq]
        simp [hx]
  exact (h.restrict s).congr_on hs.measurableSet (fun _ hx => indicator_of_mem hx f)

end Yamabe.Uhlenbeck.Estimates

end

end OAI
