module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRadialKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Recovery by a sequence of kernels
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind} {m : Face k}

lemma RadialKernel.fubini (p : RadialKernel m) {f : k.Plane → ℝ} (h : Integrable f m.g.area) :
    Integrable (p.avg f) m.g.area ∧
    (∫ x, p.avg f x ∂m.g.area) = ∫ x, f x ∂m.g.area := by
  let F (z : k.Plane × k.Plane) := f z.2 * p.ker z.1 z.2
  have meas : AEStronglyMeasurable F (m.g.area.prod m.g.area) :=
    h.aestronglyMeasurable.comp_snd.mul p.cont.aestronglyMeasurable
  have mass y : (∫ x, p.ker x y ∂m.g.area) = 1 := by
    simp_rw [fun x => p.sym x y]
    exact p.mass y
  have i : Integrable F (m.g.area.prod m.g.area) := by
    rw [integrable_prod_iff' meas]
    refine ⟨.of_forall fun y => Integrable.const_mul (f := fun x => p.ker x y) ?_ (f y),?_⟩
    · by_contra hv
      exact zero_ne_one ((integral_undef hv).symm.trans (mass y))
    · have e (x y) : ‖F (x,y)‖ = ‖f y‖ * p.ker x y :=
        (norm_mul ..).trans (congrArg _ (Real.norm_of_nonneg (p.sign _)))
      simp_rw [e,integral_const_mul,mass,mul_one]
      exact h.norm
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  simp [integral_const_mul,mass]

private lemma vanishes {f : ℕ → k.Plane → ℝ} (hi : ∀ n, Integrable (f n) m.g.area)
    (hf : ∀ n x, 0 ≤ f n x)
    (h : Tendsto (fun n => ∫ x, f n x ∂m.g.area) atTop (𝓝 0)) :
    TendstoInMeasure m.g.area f atTop 0 := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  rw [←ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal h).congr (fun n => ?_)
  rw [sub_zero,eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hf n))]
  exact lintegral_congr fun x => by rw [←ofReal_norm,Real.norm_of_nonneg (hf n x)]

lemma triple_score {a b c d : ℝ} (ha : 0 ≤ a) (h : a ≤ b+c+d) :
    a^2 ≤ 3 * (b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

lemma RadialKernel.nonneg (p : RadialKernel m) {f} (hf : ∀ x, 0 ≤ f x) (x) : 0 ≤ p.avg f x :=
  integral_nonneg fun y => mul_nonneg (hf y) (p.sign _)

variable [Keel]

lemma RadialKernel.triple (p : RadialKernel m) {x f a b c}
    (hf : p.wind x f) (ha : p.wind x a) (hb : p.wind x b) (hc : p.wind x c)
    (h : ∀ y ∈ closedBall x p.radius, f y ≤ 3 * (a y + b y + c y)) :
    p.avg f x ≤ 3 * (p.avg a x + p.avg b x + p.avg c x) := by
  unfold wind at *
  rw [←p.avg_add ha hb,←p.avg_add (ha.add hb) hc,←p.avg_mul]
  exact p.avg_mono hf (((ha.add hb).add hc).const_mul _) (.of_forall h)

variable [QuotientMetricLaws]
  {X : Type*} [MetricSpace X]

@[expose] def Readable (m : Face k) (F : k.Plane → X) :=
  ∀ K, IsCompact K → ∀ r : ℝ, 0 < r → ∃ g, Continuous g ∧
    IntegrableOn (fun y => dist (F y) (g y)^2) K m.g.area ∧
    (∫ y in K, dist (F y) (g y)^2 ∂m.g.area) ≤ r

lemma Readable.focus {F : k.Plane → X} (h : Readable m F)
    (hi : ∀ (p : RadialKernel m) x, p.wind x (fun y => dist (F y) (F x)^2)) :
    ∃ p : ℕ → RadialKernel m, (∀ n, (p n).radius ≤ 1) ∧ ∀ᵐ x ∂m.g.area,
      Tendsto (fun n => (p n).avg (fun y => dist (F y) (F x)^2) x) atTop (𝓝 0) := by
  have : Nonempty k.Plane := by cases k <;> unfold Kind.Plane <;> infer_instance
  have := Keel.proper k
  let o : k.Plane := Classical.ofNonempty
  have step (n : ℕ) (r : ℝ) (hr : 0 < r) :
      ∃ p : RadialKernel m, ∃ E, p.radius ≤ 1 ∧ Integrable E m.g.area ∧ (∀ x, 0 ≤ E x) ∧
        (∫ x, E x ∂m.g.area) ≤ r + r ∧
        ∀ x, dist x o ≤ n →
          p.avg (fun y => dist (F y) (F x)^2) x ≤ 3 * (E x + r) := by
    let K := closedBall o ((n:ℝ)+1)
    have hk : IsCompact K := isCompact_closedBall ..
    obtain ⟨g,hg,ig,eg⟩ := h K hk r hr
    let d := K.indicator (fun y => dist (F y) (g y)^2)
    have i : Integrable d m.g.area := (integrable_indicator_iff hk.measurableSet).mpr ig
    have nn (x) : 0 ≤ d x := indicator_nonneg (fun _ _ => sq_nonneg _) x
    obtain ⟨δ,hδ,w⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous hg.continuousOn)
      (Real.sqrt r) (Real.sqrt_pos_of_pos hr)
    obtain ⟨p,e⟩ := puff m (lt_min zero_lt_one (half_pos hδ))
    obtain ⟨j,t⟩ := p.fubini i
    have s := e.le.trans (min_le_left ..)
    refine ⟨p,fun x => p.avg d x + d x, s,j.add i,
      fun x => add_nonneg (p.nonneg nn x) (nn x), ?_,fun x hx => ?_⟩
    · rw [integral_add j i,t]
      unfold d
      rw [integral_indicator hk.measurableSet]
      exact add_le_add eg eg
    rw [show 3 * (p.avg d x + d x + r) =
          3 * (p.avg d x + p.avg (fun _ => r) x + p.avg (fun _ => d x) x) by
        rw [p.avg_const,p.avg_const]; ring]
    apply p.triple (hi p x) i.integrableOn (p.wind_const ..) (p.wind_const ..)
    intro y hy
    replace hy := mem_closedBall.mp hy
    have yk : y ∈ K := mem_closedBall.mpr (by linarith [dist_triangle y x o])
    have xk : x ∈ K := mem_closedBall.mpr (by linarith)
    unfold d
    rw [indicator_of_mem yk, indicator_of_mem xk,dist_comm (F x) (g x)]
    apply (triple_score dist_nonneg (dist_triangle4 (F y) (g y) (g x) (F x))).trans
    have v := w y yk x xk (hy.trans_lt
      (e.trans_lt ((min_le_right ..).trans_lt (half_lt_self hδ))))
    gcongr
    exact (pow_le_pow_left₀ dist_nonneg v.le _).trans_eq (Real.sq_sqrt hr.le)
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have t : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p E s i nn l le using fun n => step n (r n) (by unfold r; positivity)
  have z := vanishes i nn (squeeze_zero (fun n => integral_nonneg (nn n)) l
    (by simpa using t.add t))
  obtain ⟨j,hj,ae⟩ := z.exists_seq_tendsto_ae
  refine ⟨fun n => p (j n), fun n => s _, ae.mono fun x tx => ?_⟩
  change Tendsto (fun n => E (j n) x) _ (𝓝 0) at tx
  refine squeeze_zero' (.of_forall fun n => (p (j n)).nonneg (fun y => sq_nonneg _) x)
    (((tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop).eventually (eventually_ge_atTop (dist x o))).mono
      (fun n hn => le (j n) x hn)) ?_
  simpa using (tx.add (t.comp hj.tendsto_atTop)).const_mul (3:ℝ)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
