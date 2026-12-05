module

public import OAI.Yamabe.Uhlenbeck.SobolevInequality
public import OAI.Yamabe.Uhlenbeck.LpUniform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OAI

/-!
# Morrey bound on punctured balls

Average the FTC along a cone avoiding the puncture, parametrizing
segments quadratically to cancel the L8 scaling singularity.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma LpBound.affine {p : ℝ≥0∞} {f : E4 → E} {C : ℝ} {s K : Set E4}
    (h : LpBound (volume.restrict s) p f C)
    (hs : MeasurableSet s) (hk : MeasurableSet K)
    (x : E4) {a : ℝ} (ha : 0 < a) (hm : MapsTo (fun y => x + a • y) K s) :
    LpBound (volume.restrict K) p (fun y => f (x + a • y))
      (((a ^ 4)⁻¹) ^ p.toReal⁻¹ * C) := by
  let φ (y : E4) := x + a • y
  have map : (volume : Measure E4).map φ = ENNReal.ofReal ((a ^ 4)⁻¹) • volume := by
    change Measure.map ((fun z => x + z) ∘ (fun y => a • y)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ ha.ne',
      Rn.finrank, abs_of_pos (by positivity), Measure.map_smul, map_add_left_eq_self]
    fun_prop
  have bd := (h.indicator hs).smul_measure (c := (a ^ 4)⁻¹) (by positivity)
  rw [← map] at bd
  exact ((bd.of_map (by unfold φ; fun_prop)).restrict K).congr_on hk
    fun _ hy => indicator_of_mem (hm hy) f

namespace Morrey

private def path (x v : E4) (t : ℝ) (y : E4) := x + t ^ 2 • (v + y)
private def vel (v : E4) (t : ℝ) (y : E4) := (2 * t) • (v + y)

private lemma ftc (K : Set E4) (hk : IsCompact K)
    (u d : ℝ → E4 → ℝ) {a A B : ℝ}
    (hu : ContinuousOn (u 1) K)
    (hd : ContinuousOn (Function.uncurry d) (Icc 0 1 ×ˢ K))
    (hder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, HasDerivAt (fun s => u s y) (d t y) t)
    (hu0 : ∀ y, u 0 y = a)
    (hu1 : (∫ y in K, u 1 y) ≤ A)
    (hd1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖∫ y in K, d t y‖ ≤ B) :
    volume.real K * a ≤ A + B := by
  have hpair : Integrable (Function.uncurry d)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (hd.integrableOn_compact (isCompact_Icc.prod hk)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have low : -B ≤ ∫ t in Ioc 0 1, ∫ y in K, d t y := calc
    -B = ∫ _t : ℝ in Ioc 0 1, -B := by simp
    _ ≤ _ := by
      apply integral_mono_ae (integrable_const _) hpair.integral_prod_left
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (abs_le.mp (hd1 t ht)).1

  have eq : EqOn (fun y => ∫ t in Ioc 0 1, d t y) (fun y => u 1 y - a) K := by
    intro y hy
    have cs : ContinuousOn (fun t => d t y) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hd.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht, hy⟩
    dsimp only
    rw [← hu0 y, ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u t y) _ cs.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => hder t ht y hy
  rw [integral_integral_swap hpair, setIntegral_congr_fun hk.measurableSet eq,
    integral_sub (hu.integrableOn_compact hk) (continuousOn_const.integrableOn_compact hk),
    setIntegral_const, smul_eq_mul] at low
  linarith

private lemma pull {p : ℝ≥0∞} {f : E4 → E} {C : ℝ} {s K : Set E4} {x v : E4}
    (h : LpBound (volume.restrict s) p f C)
    (hs : MeasurableSet s) (hk : MeasurableSet K)
    {t : ℝ} (ht : 0 < t) (hm : MapsTo (path x v t) K s) :
    LpBound (volume.restrict K) p (fun y => f (path x v t y))
      (((t⁻¹) ^ 8) ^ p.toReal⁻¹ * C) := by
  unfold path at *
  simp only [smul_add, ← add_assoc] at hm ⊢
  rw [inv_pow, show 8 = 2 * 4 from rfl, pow_mul]
  exact h.affine hs hk _ (by positivity) hm

private lemma deriv_bound {u : E4 → ℝ} {B R : ℝ} {s K : Set E4} {x v : E4}
    (h : LpBound (volume.restrict s) 8 (fderiv ℝ u) B)
    (hs : MeasurableSet s) (hk : MeasurableSet K)
    (hR : 0 < R) (hv : ∀ y ∈ K, ‖v + y‖ ≤ R)
    {t : ℝ} (ht : 0 < t) (hm : MapsTo (path x v t) K s) :
    LpBound (volume.restrict K) 8 (fun y => fderiv ℝ u (path x v t y) (vel v t y))
      (2 * R * B) := by
  have bd := pull h hs hk ht hm
  rw [← Real.rpow_natCast_mul (by positivity)] at bd
  norm_num at bd
  rw [show 2 * R * B = (2 * t * R) * (t⁻¹ * B) by field_simp]
  apply (bd.norm.const_mul_of_nonneg (by positivity)).mono_on' hk
  intro y hy
  refine (ContinuousLinearMap.le_opNorm ..).trans ?_
  rw [mul_comm, vel, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact hv y hy

private def rhs (K : Set E4) (R A B : ℝ) :=
  A + (2 * R * B) * (volume.restrict K).real univ ^ ((1 : ℝ≥0∞)⁻¹ - 8⁻¹).toReal

private lemma estimate {u : E4 → ℝ} {R A B : ℝ} {s K : Set E4} {x v : E4}
    (hs : IsOpen s) (hk : IsCompact K) (hu : ContDiffOn ℝ 1 u s)
    (h : LpBound (volume.restrict s) 1 u A)
    (hd : LpBound (volume.restrict s) 8 (fderiv ℝ u) B)
    (hR : 0 < R) (hv : ∀ y ∈ K, ‖v + y‖ ≤ R)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (path x v t) K s) :
    volume.real K * u x ≤ rhs K R A B := by
  have h1 := hm 1 (by simp)
  unfold rhs
  apply ftc K hk (fun t y => u (path x v t y))
    (fun t y => fderiv ℝ u (path x v t y) (vel v t y))
  · exact hu.continuousOn.comp (by unfold path; fun_prop) h1
  · have cd : ContinuousOn (fun z : ℝ × E4 => fderiv ℝ u (path x v z.1 z.2))
        (Icc 0 1 ×ˢ K) :=
      (hu.continuousOn_fderiv_of_isOpen hs le_rfl).comp (by unfold path; fun_prop)
        fun _ hz => hm _ hz.1 hz.2
    exact cd.clm_apply (by unfold vel; fun_prop)

  · intro t ht y hy
    have der : HasDerivAt (fun s => path x v s y) (vel v t y) t := by
      have ht2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using! (hasDerivAt_id' t).pow 2
      exact HasDerivAt.const_add x (HasDerivAt.smul_const ht2 (v + y))
    exact ((hu.contDiffAt (hs.mem_nhds (hm t ht hy))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t der
  · simp [path]
  · simpa using (pull h hs.measurableSet hk.measurableSet zero_lt_one h1).integral_le
  · intro t ht
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    have hb := deriv_bound hd hs.measurableSet hk.measurableSet hR hv ht.1
      (hm t (Ioc_subset_Icc_self ht))
    exact (hb.weaken (by norm_num)).norm_integral_le

private lemma cone {punc : Bool} {s r δ : ℝ} (hδ : 0 < δ) (hle : s + 2 * δ ≤ r)
    {x : E4} (hx : x ∈ region punc s) :
    ∃ v : E4, (∀ y ∈ Metric.closedBall 0 δ, ‖v + y‖ ≤ 2 * δ) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (path x v t) (Metric.closedBall 0 δ) (region punc r) := by
  let v := (δ / ‖x‖) • x
  have hv : ‖v‖ ≤ δ := by
    unfold v
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases hz : x = 0
    · simpa [hz] using hδ.le
    · exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)).le
  have hyn y (hy : y ∈ Metric.closedBall (0:E4) δ) : ‖y‖ ≤ δ := by
    simpa [Metric.mem_closedBall] using hy
  have hvy y (hy : y ∈ Metric.closedBall 0 δ) : ‖v + y‖ ≤ 2 * δ := by
    rw [two_mul]
    exact (norm_add_le ..).trans (add_le_add hv (hyn _ hy))
  refine ⟨v, hvy, ?_⟩
  rintro t ⟨ht, ht'⟩ y hy
  constructor
  · unfold path
    refine (norm_add_le ..).trans_lt ((add_lt_add_of_lt_of_le hx.1 ?_).trans_le hle)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)).trans (hvy _ hy)

  · intro hp hz
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr (hx.2 hp)
    unfold path v at hz
    rw [smul_add, ← add_assoc, smul_smul] at hz
    have he : (1 + t ^ 2 * (δ / ‖x‖)) • x = -(t ^ 2 • y) := by
      rw [add_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left hz
    have he' := congrArg (‖·‖) he
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), add_mul, one_mul, mul_assoc,
      div_mul_cancel₀ _ hn.ne'] at he'
    linarith [mul_le_mul_of_nonneg_left (hyn y hy) (sq_nonneg t)]

end Morrey

open Morrey in
lemma InteriorLpBound.morrey {ι : Type*} {l : Filter ι} {punc : Bool} {r : ℝ}
    {f : ι → E4 → E} {g : ι → E4 → F}
    (h : InteriorLpBound l punc r 2 f) (hg : InteriorLpBound l punc r 8 g)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ 1 (fun x => ‖f i x‖ ^ 2) (region punc r))
    (hD : ∀ᶠ i in l, ∀ x ∈ region punc r,
      ‖fderiv ℝ (fun y => ‖f i y‖ ^ 2) x‖ ≤ ‖f i x‖ * ‖g i x‖) :
    InteriorLpBound l punc r ∞ f := by
  apply of_interior_bound
  intro s hs hsr
  obtain ⟨t, hst, htr⟩ := exists_between hsr
  obtain ⟨A, hA⟩ := h.weaken (q := 1) (by norm_num) t (hs.trans hst) htr
  obtain ⟨B, hB⟩ := hg t (hs.trans hst) htr
  let δ := (t - s) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hst)
  have hle : s + 2 * δ ≤ t := by unfold δ; linarith
  let K := Metric.closedBall (0:E4) δ
  have hk : IsCompact K := isCompact_closedBall ..
  have hvol : 0 < volume.real K :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hδ).ne' hk.measure_lt_top.ne
  have op := isOpen_region punc t
  refine ⟨rhs K (2 * δ) A B / volume.real K + 1, ?_⟩
  filter_upwards [hf, hD, hA, hB] with i hfi hDi hAi hBi
  intro x hx
  obtain ⟨v, hv, hm⟩ := cone hδ hle hx
  refine (norm_le_smoothMag (f i) 1 x).trans (add_le_add ?_ le_rfl)
  rw [le_div_iff₀ hvol, mul_comm]
  refine estimate op hk ?_ ?_ ?_ (by positivity) hv hm
  · exact smoothMag_contDiffOn (hfi.mono (region_mono htr.le)) zero_lt_one
  · exact hAi.mono (norm_smoothMag_le _ zero_le_one)
  · apply hBi.mono_on op.measurableSet
    intro y hy
    have hy' := region_mono htr.le hy
    exact smoothMag_deriv zero_lt_one
      (hfi.contDiffAt ((isOpen_region ..).mem_nhds hy')) (hDi y hy')

end Yamabe.Uhlenbeck.Estimates

end

end OAI
