module

public import OAI.NumberTheory.Langlands.LMS.Cap.Charge
public import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Lorenz
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Input of one reference to comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Cap

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands

open Set Filter Topology _root_.MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {G S : LMS C} {A : Row C}

def q (z w : S A) := quantile (displacement z w)

theorem q_mono (z w : S A) : MonotoneOn (q z w) (Ioo 0 1) := by
  simpa [q] using quantile_monotoneOn (displacement z w)

theorem q_int (z w : S A) : Integrable (q z w) :=
  (integrable_quantile _).mpr (integrable_displacement ..)

/-- Tail of increasing quantile, cut at r. -/
def tail (q : ℝ → ℝ) (r : ℝ) := ∫ t in Ioo r 1, q t

theorem q_mean (z w : S A) : tail (q z w) 0 = rk w - rk z := by
  simpa [tail, q, integral_displacement] using
    integral_quantile_comp (displacement z w) (f := fun x => x) measurable_id.aestronglyMeasurable

theorem q_tail (z w : S A) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    tail (q z w) r = lorenz (displacement z w) (1-r) := by
  have e := intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := r) (c := 1)
    (q_int z w).intervalIntegrable (q_int z w).intervalIntegrable
  rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.2.le,
    intervalIntegral.integral_of_le zero_le_one] at e
  simp only [integral_Ioc_eq_integral_Ioo] at e
  rw [← tail, ← tail, q_mean] at e
  simp only [q, integral_quantile_eq (integrable_displacement z w)
    (by simpa using Ioo_subset_Icc_self hr), displacement_univ, mass, integral_displacement] at e
  unfold q
  linarith

/-- Test estimates with explicit price of each reference displacement. -/
structure Vote (R : Solar G S) (z w : S A) (q : ℝ → ℝ) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  integrable : IntegrableOn q (Ioo 0 1)
  mono : MonotoneOn q (Ioo 0 1)
  mean : tail q 0 = rk w - rk z
  band {x y : G A} {r ε : ℝ} : r ∈ Ioo 0 1 → 0 < ε → y ∈ Icc x (shift x ε) →
    rk y - rk x = ε * (1-r) →
    R.J y w - R.J y z - (R.J x w - R.J x z) ≤ ε * tail q r
  quad (x y : G A) :
    R.J y w - R.J y z - (R.J x w - R.J x z) ≤ dist x y * d

theorem vote [JTheory.{0}] [G.Cone] (R : Solar G S) (z w : S A) :
    Vote R z w (q z w) (dist z w) where
  nonneg := dist_nonneg
  integrable := (q_int z w).integrableOn
  mono := q_mono ..
  mean := q_mean ..
  band hr _ hy he := by
    rw [q_tail _ _ hr, lorenz_qdown (integrable_displacement ..)
      (by simp; constructor <;> linarith [hr.1, hr.2]), callPayoff_displacement,
      mul_comm (1 - _)]
    exact test R z w hy he _
  quad x y := by
    linarith [R.laws.J_quad x y z w]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : Ω → LMS C} {d : Disintegration S μ L}
  {z w : S A} {f g : (i : Ω) → L i A} (hz : d.Rel z f) (hw : d.Rel w g)

include hz hw

private theorem cdf_meas (x : ℝ) :
    AEMeasurable (fun i => (displacement (f i) (g i)).real (Iic x)) μ := by
  let u t i := callPayoff (displacement (f i) (g i)) t
  let v t i := slope (callPayoff (displacement (f i) (g i))) x t
  have hu t : AEMeasurable (u t) μ := by
    simp only [u, callPayoff_displacement]
    exact (hw.avg_gap (hz.shift t)).integrable.aemeasurable
  have hv t : AEMeasurable (v t) μ := by
    simp only [v, slope_def_field]
    exact ((hu t).sub (hu x)).div_const _
  have hm : AEStronglyMeasurable (fun i => -(displacement (f i) (g i)).real (Ioi x)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] x)
      (fun t => (hv t).aestronglyMeasurable) (.of_forall fun i => ?_)
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
      ((callSecants_callPayoff (integrable_displacement ..)).right x)
  simp only [real_Iic, displacement_univ, mass, sub_eq_add_neg]
  exact aemeasurable_const.add hm.aemeasurable

private theorem q_meas {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {p : T → Ω} (hp : Measure.QuasiMeasurePreserving p ν μ)
    {r : T → ℝ} (hm : AEMeasurable r ν) (hr : ∀ᵐ t ∂ν, r t ∈ Ioo 0 1) :
    AEStronglyMeasurable (fun t => q (f (p t)) (g (p t)) (r t)) ν := by
  apply AEMeasurable.aestronglyMeasurable
  apply NullMeasurable.aemeasurable
  apply measurable_of_Iic
  intro x
  refine (nullMeasurableSet_le hm ((cdf_meas hz hw x).comp_quasiMeasurePreserving hp)).congr ?_
  filter_upwards [hr] with t ht
  exact propext (quantile_le_iff (by simpa using ht)).symm

private theorem q_joint :
    Integrable (fun p => q (f p.1) (g p.1) p.2) (μ.prod (rankMeasure 1)) := by
  refine (integrable_prod_iff (q_meas hz hw Measure.quasiMeasurePreserving_fst
    measurable_snd.aemeasurable
    (Measure.quasiMeasurePreserving_snd.ae (ae_rankMeasure 1)))).mpr
      ⟨.of_forall (fun i => (q_int (f i) (g i)).integrableOn (s := Ioo 0 1)), ?_⟩
  have e i : (∫ y, ‖q (f i) (g i) y‖ ∂(rankMeasure 1)) = rdist (f i) (g i) := by
    simpa [q, integral_abs_displacement, rankMeasure] using
      integral_quantile_comp (displacement (f i) (g i))
        (f := fun t => |t|) (by fun_prop)
  simp only [e]
  exact ((hz.avg_gap hw).add (hw.avg_gap hz)).integrable

theorem integrable_q {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Integrable (fun i => q (f i) (g i) r) μ := by
  have h {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      ∃ t ∈ Ioo a b, Integrable (fun i => q (f i) (g i) t) μ := by
    have hf : ∃ᵐ t ∂(rankMeasure 1), t ∈ Ioo a b := by
      rw [frequently_ae_iff]
      change rankMeasure 1 (Ioo a b) ≠ 0
      rw [rankMeasure, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact (hf.and_eventually (q_joint hz hw).prod_left_ae).exists
  obtain ⟨a, ha, ia⟩ := h le_rfl hr.1 hr.2.le
  obtain ⟨b, hb, ib⟩ := h hr.1.le hr.2 le_rfl
  refine (ia.norm.add ib.norm).mono' (q_meas hz hw (.id _) aemeasurable_const
    (.of_forall fun _ => hr)) (.of_forall fun i => ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hm := q_mono (f i) (g i)
  have h₁ := hm ⟨ha.1,ha.2.trans hr.2⟩ hr ha.2.le
  have h₂ := hm hr ⟨hr.1.trans hb.1, hb.2⟩ hb.1.le
  grind

private theorem tail_avg {r : ℝ} (hr : 0 ≤ r) :
    Average μ (tail (fun t => ∫ i, q (f i) (g i) t ∂μ) r)
      (fun i => tail (q (f i) (g i)) r) := by
  let u i t := q (f i) (g i) t
  have h : Integrable (Function.uncurry u) (μ.prod (volume.restrict (Ioo r 1))) :=
    (q_joint hz hw).mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Ioo_subset_Ioo hr le_rfl) le_rfl))
  exact ⟨h.integral_prod_left, integral_integral_swap h⟩

theorem vote_avg [JTheory.{0}] [G.Cone]
    {R : Solar G S} {ρ : ∀ i, Solar G (L i)}
    (h : ∀ x : G A, d.Rel (R x) (fun i => ρ i x)) :
    Vote R z w (fun r => ∫ i, q (f i) (g i) r ∂μ) (∫ i, dist (f i) (g i) ∂μ) where
  nonneg := integral_nonneg fun _ => dist_nonneg
  integrable := (q_joint hz hw).integral_prod_right
  mono _ ha _ hb hab := integral_mono
    (integrable_q hz hw ha) (integrable_q hz hw hb) (fun i => q_mono _ _ ha hb hab)
  mean := by
    rw [← (tail_avg hz hw le_rfl).integral_eq]
    simp only [q_mean]
    exact (hw.avg_rk.sub hz.avg_rk).integral_eq
  band hr he hy hxy := by
    rw [← (tail_avg hz hw hr.1.le).integral_eq]
    exact av_le h hz hw _ _ (tail_avg hz hw hr.1.le).integrable
      (fun i => (vote ..).band hr he hy hxy)
  quad x y :=
    av_le h hz hw _ _ (integrable_dist hz hw)
      (fun i => (vote ..).quad x y)

end OAI.NumberTheory.Langlands.LMS.Cap
