module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatGrowthWeights
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatKernelRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPlaneComparison

/-!
# Uniform heat regularity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}
  {X : Type*} [MetricSpace X]

structure DigitBand (m : Face k) (F : ℝ → k.Plane → X) : Prop where
  against (z : X) : GlobalSubsolution m (fun t x => dist (F t x) z ^ 2)
  shift (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    GlobalSubsolution m (fun t x => dist (F t x) (F t (a x)) ^ 2)

lemma RadialKernel.wind_comp [Keel] {m : Face k} (p : RadialKernel m)
    (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) {f} {x} (hf : p.wind (a x) f) :
    p.wind x (f ∘ a) := by
  unfold wind IntegrableOn
  have e : closedBall x p.radius = a ⁻¹' closedBall (a x) p.radius := by ext; simp
  rw [e]
  unfold wind IntegrableOn at hf
  exact (((m.pres a ha).restrict_preimage measurableSet_closedBall).integrable_comp
    hf.aestronglyMeasurable).mpr hf

def spatialBoundSq (v a T : ℝ) :=
  let b := 2*(3*a+v)
  3 * (isometryFactor v a ^2 * Real.exp b * Real.exp (rate b * T))

def spatialBound (v a T : ℝ) := Real.sqrt (spatialBoundSq v a T)

lemma spatialBoundSq_pos {v} (hv : 0 < v) (a T) : 0 < spatialBoundSq v a T := by
  unfold spatialBoundSq isometryFactor; dsimp; positivity

lemma spatialEstimate_pos {v} (hv : 0 < v) (a T) : 0 < spatialBound v a T :=
  Real.sqrt_pos_of_pos (spatialBoundSq_pos hv a T)

variable [Keel] [QuotientMetricLaws]
  {v : ℝ} (hv : Stride v)
  {a} {P : k.Plane → ℝ} (w : GrowthWeight a P)
  {m : Face k} {F : ℝ → k.Plane → X} (h : DigitBand m F)
  (hf : SupportedAction P 1 (F 0)) {T t : ℝ}

include hv w h hf

lemma DigitBand.space [CompleteSpace X] (ht : t ∈ Icc 0 T) (hr : Readable m (F t)) :
    ∃ g, Reach P (spatialBound v a T) g ∧ g =ᵐ[m.g.area] F t := by
  let d (x y) := dist (F t y) (F t x)^2
  have i (p : RadialKernel m) x : p.wind x (d x) := (h.against _).wind p ht.1 x
  obtain ⟨p,s,ae⟩ := hr.focus i
  apply Exists.imp (fun g hg => ⟨hg.1,ae.mono hg.2⟩) (reach_dense w (Measure.dense_of_ae ae) ?_)
  intro x hx y hy l
  obtain ⟨g,hg,rfl,e⟩ := hf.shift w hv l
  let b := 2*(3*a+v)
  have bn : 0 ≤ b := by have := w.nn; have := hv.1; unfold b; positivity
  let C := (isometryFactor v a * P x * dist x (g x))^2
  let L := C * Real.exp b * Real.exp (rate b*T)
  let D z := dist (F t z) (F t (g z))^2
  have sh := h.shift g hg
  have u n : (p n).avg D x ≤ L := by
    have cn : 0 ≤ C := sq_nonneg _
    apply (sh.center (p n) (s n) le_rfl ht.1 bn cn (q := x) (b := 0)
      (.of_forall fun z => by rw [add_zero]; exact e z)).trans
    rw [add_zero,sub_zero]
    unfold L
    have := rate_nonneg bn
    have := mul_le_of_le_one_right bn (s n)
    gcongr
    exact ht.2
  change Tendsto (fun n => (p n).avg (d x) x) atTop (𝓝 0) at hx
  change Tendsto (fun n => (p n).avg (d (g x)) (g x)) atTop (𝓝 0) at hy
  have z : dist (F t x) (F t (g x)) ^ 2 ≤ 3 * (0 + L + 0) := by
    apply ge_of_tendsto (((hx.add_const L).add hy).const_mul 3)
    refine .of_forall fun n => ?_
    rw [←(p n).avg_comp g hg, ←(p n).avg_const (dist _ _ ^ 2) x]
    apply ((p n).triple ((p n).wind_const ..) (i _ x) (sh.wind (p n) ht.1 x)
      ((p n).wind_comp g hg (i _ (g x))) (fun z _ => ?_)).trans
    · gcongr
      exact u n
    · apply triple_score dist_nonneg
      rw [dist_comm (F t z) (F t x)]
      exact dist_triangle4 ..
  have := spatialEstimate_pos hv.1 a T
  have := w.pos x
  apply le_of_sq_le_sq _ (by positivity)
  apply z.trans_eq
  rw [mul_pow,mul_pow,spatialBound,Real.sq_sqrt (spatialBoundSq_pos hv.1 a T).le]
  dsimp [L,C,spatialBoundSq,b]
  ring

lemma DigitBand.reach [CompleteSpace X] (ht : t ∈ Icc 0 T) (hc : Continuous (F t)) :
    Reach P (spatialBound v a T) (F t) := by
  have r : Readable m (F t) := fun _ _ _ hr => ⟨F t,hc,by simp,by simpa using hr.le⟩
  obtain ⟨g,hg,e⟩ := h.space hv w hf ht r
  rwa [←MeasureTheory.Measure.eq_of_ae_eq e (hg.veil w).lip.continuous hc]

omit hv w h hf

omit [Keel] [QuotientMetricLaws] in
lemma warming {r u U : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (h : u ≤ U) :
    Real.exp (r*u) - 1 ≤ (Real.exp (r*U)*r) * u := by
  have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r*u))) (Real.exp_pos (r*u)).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at z
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left h hr)) (mul_nonneg hr hu))
  linarith

def temporalBoundSq (v a T : ℝ) :=
  (spatialBound v a T * Real.exp a)^2 *
    (Real.exp (rate (2*a+2) * T) * rate (2*a+2))

omit [Keel] [QuotientMetricLaws] in
lemma temporalBoundSq_nonneg (v) {a} (ha : 0 ≤ a) (T) : 0 ≤ temporalBoundSq v a T := by
  have := rate_nonneg (show 0 ≤ 2*a+2 by positivity)
  unfold temporalBoundSq; positivity

variable [CompleteSpace X] (hc : ∀ t ≥ 0, Continuous (F t))
include hv w h hf hc

lemma DigitBand.time {s} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x) :
    dist (F t x) (F s x) ^ 2 ≤ temporalBoundSq v a T * P x ^ 2 * |t-s| := by
  wlog he : s ≤ t
  · rw [dist_comm,abs_sub_comm]; exact this hv w h hf hc ht hs _ (le_of_not_ge he)
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  let C := (spatialBound v a T * P x * Real.exp a)^2
  have init y : dist (F s y) (F s x)^2 ≤ C * halo x (2*a+2) y + -C := by
    rw [dist_comm,←sub_eq_add_neg,←mul_sub_one]
    exact ((h.reach hv w hf hs (hc s hs.1)).veil w).square w (spatialEstimate_pos hv.1 a T) x y
  have cn : 0 ≤ C := sq_nonneg _
  have nn : 0 ≤ 2*a+2 := by linarith [w.nn]
  apply ((h.against _).sharp hs.1 he
    (((hc t ht.1).continuousAt.dist continuousAt_const).pow _) nn cn
    (.of_forall init)).trans
  rw [←sub_eq_add_neg,←mul_sub_one]
  apply (mul_le_mul_of_nonneg_left
    (warming (rate_nonneg nn) (sub_nonneg.mpr he)
      ((sub_le_self t hs.1).trans ht.2)) cn).trans_eq
  unfold C temporalBoundSq; ring

lemma DigitBand.tempo {s} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x) :
    dist (F t x) (F s x) ≤ √(temporalBoundSq v a T) * P x * √(|t-s|) := by
  have := w.pos x
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [mul_pow,Real.sq_sqrt (temporalBoundSq_nonneg v w.nn T),
    Real.sq_sqrt (abs_nonneg _)] using h.time hv w hf hc hs ht x

lemma DigitBand.cont :
    ContinuousOn (Function.uncurry F) (Ici 0 ×ˢ univ) := by
  rintro ⟨s,x⟩ ⟨hs,_⟩
  let T := s+1
  have hi : s < T := by simp [T]
  have ls : s ∈ Icc 0 T := ⟨hs,hi.le⟩
  let e (p : ℝ × k.Plane) :=
    √(temporalBoundSq v a T) * P p.2 * √(|p.1-s|) + dist (F s p.2) (F s x)
  have ce : Continuous e := by
    have := w.continuous
    have := hc s hs
    unfold e
    fun_prop
  have eq : e (s,x) = 0 := by simp [e]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto e _ (𝓝 0) from by rw [←eq]; exact ce.continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((continuous_fst.tendsto (s,x)) (ge_mem_nhds hi))]
    with p hp hpt
  exact (dist_triangle _ (F s p.2) _).trans
    (add_le_add (h.tempo hv w hf hc ls ⟨hp.1,hpt⟩ _) le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
