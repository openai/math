module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Rescaling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RateContinuity
import Mathlib.Analysis.Convex.Jensen

/-!
# Winding the radii

Use just the supporting inequality in box directions. Joint widening
allowed downwards from any legal upper box corner.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

lemma support_axes {κ : Type*} [Fintype κ] [DecidableEq κ] {s : Set (κ → ℝ)}
    {f : (κ → ℝ) → ℝ} (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 0)
    (d : κ → ℝ) (hd : ∀ i, HasDerivAt (fun t => f (Pi.single i t)) (d i) 0)
    {x : κ → ℝ} (hx : x ∈ s) :
    ∑ i, d i * x i ≤ f x - f 0 := by
  let g (y) := f y - f 0
  have hg : ConvexOn ℝ s g := hf.sub (concaveOn_const _ hf.1)
  let y (i) (t : ℝ) : κ → ℝ := Pi.single i (-(x i)*t)
  have der (i) : HasDerivAt (fun t => f (y i t)) (d i * (-(x i))) 0 := by
    have h : HasDerivAt (fun t => f (Pi.single i t)) (d i) (-(x i)*0) := by simpa using hd i
    simpa [Function.comp_def,y] using h.comp 0 ((hasDerivAt_id' _).const_mul _)
  have l (i) : Tendsto (fun t => -(t⁻¹ * g (y i t))) (𝓝[>] 0) (𝓝 (d i * x i)) := by
    simpa [g,y] using ((der i).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).neg
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, y i t ∈ s := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (y i) := (continuous_single i).comp (continuous_const.mul continuous_id')
    exact ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (eventually_mem_set.mpr (by simpa [y] using hs))
  change _ ≤ g x
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ => l i)
  filter_upwards [e,self_mem_nhdsWithin] with t ey (ht : 0 < t)
  let p (i : Option κ) := i.elim x (fun j => y j t)
  let w (i : Option κ) := i.elim t (fun _ => 1)
  have wt : 0 < ∑ i, w i := by simp [w,Fintype.sum_option]; positivity
  have z := hg.map_centerMass_le (p := p)
    (fun i _ => by cases i with | none => exact ht.le | some _ => exact zero_le_one) wt
    (fun i _ => by cases i with | none => exact hx | some j => exact ey j)
  have zp : ∑ i, w i • p i = 0 := by
    simp only [Fintype.sum_option,w,p,y,Option.elim_none,Option.elim_some,one_smul]
    rw [Finset.univ_sum_single (fun i => -(x i)*t)]
    ext; simp [mul_comm]
  rw [Finset.centerMass,zp,smul_zero,show g 0 = 0 from sub_self _,
    Finset.centerMass,smul_eq_mul, inv_mul_eq_div, le_div_iff₀ wt,zero_mul,
    Fintype.sum_option] at z
  simp only [w,p,Function.comp_apply,Option.elim_none,Option.elim_some,one_mul,smul_eq_mul] at z
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← mul_neg, inv_mul_eq_div, div_le_iff₀ ht]
  linarith

variable [IsSurface S] [CompactSpace S] {ι : Type} [Finite ι]
  {P : ι → Port S} {X : Type*} [MetricSpace X] [WSpace X] [Space X]
  [Nonempty X]

/-- All boxes sharing an upper corner r. -/
def Torque (a : ι → X) : Prop :=
  ∀ (P : ι → Port S) {r x : ι → ℝ}, Legal (widen P r) → 0 ≤ r → x ≤ r →
    ∑' i, boundaryRate P a i * x i ≤ fee (widen P x) a - fee P a

variable [CompleteSpace X] [DiskSpace X]

theorem torque [PureSpace X] (a : ι → X) : Torque (S := S) a := by
  classical
  let := Fintype.ofFinite ι
  intro P r x h hr hx
  have hp := h.widen_mono hr
  rw [widen_zero] at hp
  obtain ⟨s, hs, hk⟩ := h.buffer
  change Legal (widen _ (fun _ => s)) at hk
  rw [widen_widen] at hk
  have pos (i) : r i < (r + (fun _ => s) : ι → ℝ) i := lt_add_of_pos_right _ hs
  have hz := support_axes ((hk.rates X).box_wide a)
    (eventually_all.mpr fun i => ((continuous_apply i).tendsto _).eventually
      (ge_mem_nhds ((hr i).trans_lt (pos i)))) (boundaryRate P a)
    (fun i => by
      simp_rw [widen_single]
      exact (hp.rates X).radius i a (hp.filled a))
    (x := x) (fun i => (hx i).trans (pos i).le)
  simpa only [tsum_fintype,widen_zero] using hz

variable [MeromorphicJets.ImmersionExistence]

theorem Torque.line {a : ι → X} (h : Torque (S := S) a) (hp : Legal P) (x : ι → ℝ) :
    HasDerivAt (fun t : ℝ => fee (widen P (t • x)) a) (∑' i, boundaryRate P a i * x i) 0 := by
  -- slope squeeze via abs
  rw [hasDerivAt_iff_tendsto_slope]
  let n (P : ι → Port S) := ∑' i, boundaryRate P a i * x i
  have hx : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) :=
    by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
      (s := {0}ᶜ) (a := (0:ℝ)))).smul_const x
  have k : Tendsto (fun t => n (widen P (t • x))) (𝓝[≠] (0:ℝ)) (𝓝 (n P)) := by
    let := Fintype.ofFinite ι
    simp_rw [n,tsum_fintype]
    refine tendsto_finsetSum _ fun i _ => .mul_const _ ?_
    have r := boundaryRate_cont hp a i
    simp only [ContinuousAt,widen_zero] at r
    simpa [Function.comp_def] using r.comp (hx.prodMk_nhds (tendsto_const_nhds (x := a)))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨r,hr,g⟩ := hp.buffer
  let b : ι → ℝ := fun _ => r
  change Legal (widen P b) at g
  filter_upwards [Metric.tendsto_nhds.mp k ε he, self_mem_nhdsWithin,
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp hx i).eventually_le_const hr] with
    t ht (t0 : t ≠ 0) (tb : t • x ≤ b)
  have lo := h P g (fun _ => hr.le) tb
  have hi := h (widen P (t • x)) (by rw [widen_widen,add_sub_cancel]; exact g)
    (sub_nonneg.mpr tb)
    (show -(t • x) ≤ b - (t • x) from by rw [le_sub_iff_add_le, neg_add_cancel]; exact fun _ => hr.le)
  rw [widen_widen,add_neg_cancel,widen_zero] at hi
  simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,mul_neg,mul_left_comm _ t,tsum_neg,
    tsum_mul_left] at hi lo
  rw [Real.dist_eq] at ht
  rw [Real.dist_eq,slope_def_field,sub_zero,zero_smul,widen_zero,
    div_sub' t0, abs_div, div_lt_iff₀ (abs_pos.mpr t0)]
  rw [abs_of_nonneg (sub_nonneg.mpr lo)]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ht (abs_pos.mpr t0))
  rw [← abs_mul]
  apply le_trans _ (le_abs_self _)
  unfold n
  linarith only [hi]

omit [MeromorphicJets.ImmersionExistence] in
theorem boundaryRate_eq (hp : Legal P) {a : ι → X} {f : S → X} (hf : Filled P a f)
    (i : ι) :
    boundaryRate P a i = Real.pi * ∫ z, speed f (P i) (a i) z ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure := by
  obtain ⟨w,hw,h⟩ := hp.buffer
  have e (z : Circle) : rpm P a i z = speed f (P i) (a i) z := by
    unfold rpm speed limUnder
    apply congrArg
    apply Filter.map_congr
    filter_upwards [Ioc_mem_nhdsGT hw] with t ht
    rw [(hp.filled _).unique hp hf ((h.width hw i).read_bay ht.2 z)]
  simp only [boundaryRate,e]

theorem Torque.radius {a : ι → X} {f : S → X} (h : Torque (S := S) a) (hp : Legal P)
    (hf : Filled P a f) (i : ι) :
    HasDerivAt (fun t => fee (swell P i t) a)
      (Real.pi * ∫ z, speed f (P i) (a i) z ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure) 0 := by
  classical
  rw [← boundaryRate_eq hp hf]
  have l := h.line hp (Pi.single i 1)
  simp_rw [← Pi.single_smul,smul_eq_mul,mul_one,widen_single] at l
  simpa [Pi.single_apply] using l

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
