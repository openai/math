module

public import OAI.Yamabe.Surgery.Drilling.TaperProfiles
public import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace OAI

/-! Elementary estimates, identities, smoothness. -/

public section

noncomputable section
namespace Yamabe.Surgery.Drilling.Taper.Profiles

open Set Real

local notation "Mat" => (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)

variable {R t r : ℝ}

theorem transition_mem (x : ℝ) : smoothTransition x ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩

private theorem mul_unit {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x * y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

theorem phases_zero (ht : t ≤ 0) :
    cigarTime t = 0 ∧ stretchTime t = 0 ∧ expansionTime t = 0 :=
  ⟨smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)⟩

theorem phases_one (ht : 1 ≤ t) :
    cigarTime t = 1 ∧ stretchTime t = 1 ∧ expansionTime t = 1 :=
  ⟨smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)⟩

theorem cigarTime_one (ht : 1 ≤ 3*t) : cigarTime t = 1 := smoothTransition.one_of_one_le ht

theorem stretchTime_zero (ht : 3*t ≤ 1) : stretchTime t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

theorem stretchTime_one (ht : 2 ≤ 3*t) : stretchTime t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem expansionTime_zero (ht : 3*t ≤ 2) : expansionTime t = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)

theorem blend_mem (t r : ℝ) : blend t r ∈ Icc 0 1 :=
  mul_unit (transition_mem _) (transition_mem _)

theorem blend_inner (hr : r ≤ 5) : blend t r = cigarTime t := by
  rw [blend, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem blend_outer (hr : 6 ≤ r) : blend t r = 0 := by
  rw [blend, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem bump_mem (r : ℝ) : bump r ∈ Icc 0 1 :=
  mul_unit (transition_mem _) (transition_mem _)

theorem bump_inner (hr : r ≤ 2) : bump r = 0 := by
  rw [bump, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem bump_outer (hr : 4 ≤ r) : bump r = 0 := by
  have h : 4*(4-r) ≤ 0 := by linarith
  rw [bump, smoothTransition.zero_of_nonpos h, mul_zero]

theorem bump_one (hr : r ∈ Icc 2.25 3.75) : bump r = 1 := by
  rw [bump, smoothTransition.one_of_one_le (by linarith [hr.1]),
    smoothTransition.one_of_one_le (by linarith [hr.2]), mul_one]

theorem axial_mem (R t r : ℝ) : axial R t r ∈ Icc 1 (1 + exp (0.75*R)) := by
  have h : stretchTime t * bump r ∈ Icc 0 1 := mul_unit (transition_mem _) (bump_mem _)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg h.1 (exp_pos _).le)
  · exact add_le_add le_rfl (mul_le_of_le_one_left (exp_pos _).le h.2)

theorem smoothPosPart_zero {y : ℝ} (hy : y ≤ 0) : smoothPosPart y = 0 := by
  rw [smoothPosPart, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem smoothPosPart_linear {y : ℝ} (hy : 1/4 ≤ y) : smoothPosPart y = y := by
  rw [smoothPosPart, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem smoothPosPart_mem {y : ℝ} (hy : 0 ≤ y) : smoothPosPart y ∈ Icc 0 y :=
  ⟨mul_nonneg hy (smoothTransition.nonneg _),
    mul_le_of_le_one_right hy (smoothTransition.le_one _)⟩

theorem smoothClip_zero (hR : 1 ≤ R) {y : ℝ} (hy : y ≤ 0) : smoothClip R y = 0 := by
  rw [smoothClip, smoothPosPart_zero hy, smoothPosPart_linear (by linarith), zero_add, sub_self]

theorem smoothClip_full (hR : 1 ≤ R) {y : ℝ} (hy : R ≤ y) : smoothClip R y = R := by
  rw [smoothClip, smoothPosPart_linear (by linarith), smoothPosPart_zero (sub_nonpos.mpr hy)]
  ring

theorem smoothClip_mem (hR : 1 ≤ R) (y : ℝ) : smoothClip R y ∈ Icc 0 R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  rcases le_total y 0 with h|h
  · rw [smoothClip_zero hR h]; exact left_mem_Icc.mpr hR0
  rcases le_total R y with k|k
  · rw [smoothClip_full hR k]; exact right_mem_Icc.mpr hR0
  obtain ⟨h₁,h₂⟩ := smoothPosPart_mem h
  obtain ⟨k₁,k₂⟩ := smoothPosPart_mem (sub_nonneg.mpr k)
  unfold smoothClip
  constructor <;> linarith only [h₁,h₂,k₁,k₂]

theorem torusScale_pos (R t r : ℝ) : 0 < torusScale R t r := exp_pos _

theorem torusScale_mem (hR : 1 ≤ R) (t r : ℝ) : torusScale R t r ∈ Icc (exp (-R)) 1 := by
  obtain ⟨h₁,h₂⟩ := smoothClip_mem hR (logCoord R r)
  constructor
  · exact exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) h₁))
  · have h : expansionTime t * smoothClip R (logCoord R r) ≤ R :=
      (mul_le_of_le_one_left h₁ (smoothTransition.le_one _)).trans h₂
    exact exp_le_one_iff.mpr (by linarith only [h])

theorem torusScale_inner (hR : 1 ≤ R) (hr : r ≤ 2.5) :
    torusScale R t r = exp (-R + expansionTime t * R) := by
  have h : R ≤ logCoord R r :=
    le_mul_of_one_le_right (zero_le_one.trans hR) (by linarith)
  rw [torusScale, smoothClip_full hR h]

theorem torusScale_outer (hR : 1 ≤ R) (hr : 3.5 ≤ r) : torusScale R t r = exp (-R) := by
  have h : logCoord R r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hR) (sub_nonpos.mpr hr)
  rw [torusScale, smoothClip_zero hR h, mul_zero, add_zero]

theorem shape_zero : shape 0 = corner := by simp [shape]

theorem shape_one : shape 1 = hex := by simp [shape]

theorem det_formula (m : Mat) :
    m.det = (m (1,0)).1 * (m (0,1)).2 - (m (0,1)).1 * (m (1,0)).2 := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_conj _ (LinearEquiv.finTwoArrow ℝ ℝ).symm,
    ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply]
  rfl

theorem det_smul (a : ℝ) (m : Mat) : (a • m).det = a^2 * m.det := by
  simp [ContinuousLinearMap.det, Module.finrank_prod]

theorem shape_det (a : ℝ) :
    (shape a).det =
      (1-a)^2 * (1/40)^2 +
      ((1-a) * (1/40) * a) * (8*(2/√3) - √3) +
      a^2 * (√3 * (2/√3)) := by
  rw [det_formula]
  simp [shape, corner, hex, entryMatrix]
  ring

theorem shape_det_pos {a : ℝ} (ha : a ∈ Icc 0 1) : 0 < (shape a).det := by
  have hcross : 0 ≤ 8*(2/√3) - √3 := by
    have h : 0 < √3 := by positivity
    rw [← mul_div_assoc, sub_nonneg, le_div_iff₀ h, mul_self_sqrt (by norm_num)]
    norm_num
  have hone : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  rw [shape_det]
  rcases ha.1.eq_or_lt with h|h
  · subst a
    norm_num
  · positivity

theorem frame_det_pos (R t r : ℝ) : 0 < (frame R t r).det := by
  rw [frame, det_smul]
  exact mul_pos (sq_pos_of_pos (torusScale_pos ..)) (shape_det_pos (blend_mem ..))

open scoped ContDiff

theorem shape_smooth : ContDiff ℝ ∞ shape := by unfold shape; fun_prop

theorem frame_compact :
    ∃ K : Set (Mat), IsCompact K ∧ (∀ m ∈ K, 0 < m.det) ∧
      ∀ R, 1 ≤ R → ∀ t r : ℝ,
        ∃ k ∈ Icc (exp (-R)) 1, ∃ m ∈ K, frame R t r = k • m := by
  refine ⟨shape '' Icc 0 1, isCompact_Icc.image shape_smooth.continuous, ?_, ?_⟩
  · rintro _ ⟨_,ha,rfl⟩; exact shape_det_pos ha
  · intro R hR t r
    exact ⟨_, torusScale_mem hR t r, _, mem_image_of_mem _ (blend_mem ..), rfl⟩

theorem frame_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ R t r : ℝ,
      ‖frame R t r‖^2 ≤ C * (frame R t r).det := by
  have hc := shape_smooth.continuous
  have hon : ContinuousOn (fun a ↦ ‖shape a‖^2 / (shape a).det) (Icc 0 1) :=
    (hc.norm.pow 2).continuousOn.div
      (ContinuousLinearMap.continuous_det.comp hc).continuousOn
      (fun _ ha ↦ (shape_det_pos ha).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn hon).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro R t r
  set a := blend t r
  have ha : a ∈ Icc 0 1 := blend_mem ..
  have h : ‖shape a‖^2 ≤ max C 1 * (shape a).det :=
    (div_le_iff₀ (shape_det_pos ha)).mp
      (le_trans (hC (mem_image_of_mem _ ha)) (le_max_left ..))
  rw [frame, det_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (torusScale_pos ..), mul_pow,
    mul_left_comm (max C 1)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem frame_det_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ R t r : ℝ,
      (frame R t r).det ≤ C * torusScale R t r ^ 2 := by
  have hc := ContinuousLinearMap.continuous_det.comp shape_smooth.continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=1) |>.image hc).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  intro R t r
  rw [frame, det_smul, mul_comm (max C 1)]
  exact mul_le_mul_of_nonneg_left
    (le_trans (hC (mem_image_of_mem _ (blend_mem ..))) (le_max_left ..)) (sq_nonneg _)

-- Smooth recipe lemmas. Concrete uncurried domains for simplicity.
theorem blend_smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ ↦ blend p.1 p.2) := by
  unfold blend cigarTime
  fun_prop

theorem axial_smooth (R : ℝ) : ContDiff ℝ ∞ (fun p : ℝ×ℝ ↦ axial R p.1 p.2) := by
  unfold axial stretchTime bump
  fun_prop

theorem torusScale_smooth (R : ℝ) : ContDiff ℝ ∞ (fun p : ℝ×ℝ ↦ torusScale R p.1 p.2) := by
  unfold torusScale expansionTime smoothClip logCoord smoothPosPart
  fun_prop

theorem frame_smooth (R : ℝ) : ContDiff ℝ ∞ (fun p : ℝ×ℝ ↦ frame R p.1 p.2) :=
  (torusScale_smooth R).smul (shape_smooth.comp blend_smooth)

end Yamabe.Surgery.Drilling.Taper.Profiles

end

end

end OAI
