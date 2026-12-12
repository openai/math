module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRadialKernel
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWeightedLaplacian
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPositiveTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactRestrictions

/-!
# Smoothed solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open InnerProductSpace
open scoped Laplacian

variable {k : Kind} {m : Face k}

def canvas (m : Face k) (s : Set k.Plane) := m.ch '' s

lemma coordinateImage_compact {s} (h : IsCompact s) : IsCompact (canvas m s) :=
  h.image m.continuous

lemma coordinateImage_source {s} : canvas m s ⊆ m.c.source :=
  image_subset_iff.mpr fun x _ => m.sch x

lemma coordinateImage_image {s} : m.c '' canvas m s = s := by
  rw [canvas,image_image]
  simp

structure Sketch (m : Face k) (s : Set k.Plane) (D : ℝ → k.Plane → ℝ) : Prop where
  heat : Subcaloric (canvas m s) m.w (fun t => D t ∘ m.c)
  int {K} : K ⊆ s → IsCompact K → ∀ t ≥ 0, IntegrableOn (D t) K m.g.area

namespace Sketch

variable {s K : Set k.Plane} (hs : K ⊆ s) (hk : IsCompact K)
  {D} (hd : Sketch m s D) (p : RadialKernel m)
  {x : k.Plane} (hx : closedBall x p.radius ⊆ K) {t : ℝ}
include hk hx

lemma torch : ∃ φ, Torch (canvas m K) φ ∧ EqOn φ (p.ker x ∘ m.c) m.c.source := by
  let φ := m.c.source.indicator (p.ker x ∘ m.c)
  have eq : EqOn φ (p.ker x ∘ m.c) m.c.source := fun _ hz => indicator_of_mem hz _
  have out {z} (hz : z ∉ canvas m K) : φ z = 0 := by
    by_cases h : z ∈ m.c.source
    · rw [eq h]
      exact p.off (fun hy => hz ⟨_,hx hy,m.chc h⟩)
    · exact indicator_of_notMem h _
  refine ⟨φ, ⟨?_,@out,indicator_nonneg (fun _ _ => p.sign _)⟩,eq⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ canvas m K
  · apply ContDiffAt.congr_of_eventuallyEq _ (eq.eventuallyEq_of_mem
      (m.c.open_source.mem_nhds (coordinateImage_source hz)))
    simpa [Function.comp_def] using (p.both (m.sch x) (coordinateImage_source hz)).comp z
      (f := fun z => (m.ch x,z)) (by fun_prop)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (((coordinateImage_compact hk).isClosed.isOpen_compl.eventually_mem hz).mono fun _ h => out h)

include hs hd

lemma avg_eq (ht : 0 ≤ t) :
    p.avg (D t) x = reading (canvas m K) (D t ∘ m.c)
      (fun z => p.ker x (m.c z) * m.w z) := by
  have int := (hd.int hs hk t ht).mul_continuousOn (p.cont_right x).continuousOn hk
  have e := (weigh m.c m.g (coordinateImage_compact hk).measurableSet coordinateImage_source
    (f := fun y => D t y * p.ker x y) (by rwa [coordinateImage_image])).2
  rw [coordinateImage_image] at e
  rw [p.avg_on hx, e]
  apply integral_congr_ae
  exact .of_forall fun _ => by simp [Face.w]; ring

omit hx

lemma clears (ht : 0 ≤ t) :
    Clears (canvas m K) (𝓝[Ici 0] t) (fun t => D t ∘ m.c) (D t ∘ m.c) :=
  let int := @hd.heat.slice _ (image_mono hs) (coordinateImage_compact hk)
  ⟨int ht, eventually_of_mem self_mem_nhdsWithin (fun _ h => int h),
    hd.heat.trace (image_mono hs) (coordinateImage_compact hk) ht⟩

lemma avg_cont {P : Set k.Plane} (hc : IsCompact P)
    (hp : ∀ x ∈ P, closedBall x p.radius ⊆ K) :
    ContinuousOn (Function.uncurry (fun t => p.avg (D t))) (Ici 0 ×ˢ P) := by
  apply ContinuousOn.congr _ (fun tx h => hd.avg_eq hs hk p (hp _ h.2) h.1)
  intro tx h
  refine ((hd.clears hs hk h.1).comp
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.1))).test_param
    (coordinateImage_compact hk) hc (φ := fun x z => p.ker x (m.c z) * m.w z) ?_ h.2
    (continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2))
  have mz : MapsTo Prod.snd (P ×ˢ canvas m K) m.c.source := fun _ h => coordinateImage_source h.2
  exact (p.cont.comp_continuousOn (continuousOn_fst.prodMk
    (m.c.continuousOn.comp continuousOn_snd mz))).mul
      (m.w_cont.comp continuousOn_snd mz)

lemma lap [Keel] (hx : ∀ᶠ y in 𝓝 x, closedBall y p.radius ⊆ K)
    (ht : 0 ≤ t) {φ} (e : EqOn φ (p.ker x ∘ m.c) m.c.source) :
    m.Nice (p.avg (D t)) x ∧
    m.lap (p.avg (D t)) x = reading (canvas m K) (D t ∘ m.c) (Δ φ) := by
  let w z := (D t ∘ m.c) z * m.w z
  let f (pair : ℂ × ℂ) := p.ker (m.c pair.1) (m.c pair.2)
  have hw : IntegrableOn w (canvas m K) :=
    (hd.clears hs hk ht).base.mul_continuousOn (m.w_cont.mono coordinateImage_source) (coordinateImage_compact hk)
  obtain ⟨hc,hl⟩ := Lens.lap m.c.open_source (coordinateImage_compact hk) hw (f := f)
    (fun _ h => p.both h.1 (coordinateImage_source h.2)) (m.sch x)
  have tx : Tendsto m.c (𝓝 (m.ch x)) (𝓝 x) := by simpa using (m.c.continuousAt (m.sch x)).tendsto
  have he : p.avg (D t) ∘ m.c =ᶠ[𝓝 (m.ch x)] fun z =>
      ∫ y in canvas m K, w y • f (z,y) := by
    filter_upwards [tx.eventually hx] with z hz
    rw [Function.comp_apply, hd.avg_eq hs hk p hz ht]
    exact integral_congr_ae (.of_forall fun _ => by simp [w,f]; ring)
  refine ⟨hc.congr_of_eventuallyEq he, ?_⟩
  rw [Face.lap, (laplacian_congr_nhds he).self_of_nhds, hl, ←integral_div]
  apply setIntegral_congr_fun (coordinateImage_compact hk).measurableSet
  intro z hz
  have hz := coordinateImage_source hz
  have sym := p.lap_sym x (m.c z)
  rw [Face.lap,Face.lap,m.chc hz] at sym
  change _ = Δ (fun u => f (u,z)) (m.ch x) / _ at sym
  beta_reduce
  rw [smul_eq_mul, mul_div_assoc, ←sym,
    (laplacian_congr_nhds (e.eventuallyEq_of_mem (m.c.open_source.mem_nhds hz))).self_of_nhds]
  unfold w
  field_simp [(m.w_pos hz).ne']

end Sketch

structure SmoothSubsolution (m : Face k) (F : ℝ → k.Plane → ℝ) (x : k.Plane) : Prop where
  nice {t : ℝ} (ht : 0 ≤ t) : m.Nice (F t) x
  continuous : ContinuousOn (fun t => m.lap (F t) x) (Ici 0)
  melt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    F b x - F a x ≤ ∫ t in a..b, m.lap (F t) x

lemma Sketch.smoothSubsolution [Keel] {s K : Set k.Plane} (hs : K ⊆ s) (hk : IsCompact K)
    {D} (hd : Sketch m s D) (p : RadialKernel m) {x : k.Plane}
    (hx : ∀ᶠ y in 𝓝 x, closedBall y p.radius ⊆ K) :
    SmoothSubsolution m (fun t => p.avg (D t)) x := by
  obtain ⟨φ,hφ,e⟩ := Sketch.torch hk p hx.self_of_nhds
  have lap (t : ℝ) (ht : 0 ≤ t) := (hd.lap hs hk p hx ht e).2
  have hc := coordinateImage_compact (m := m) hk
  have sub : canvas m K ⊆ canvas m s := image_mono hs
  refine ⟨fun ht => (hd.lap hs hk p hx ht e).1,
    ContinuousOn.congr ?_ (fun _ ht => lap _ ht), fun {a b} ha hab => ?_⟩
  · exact fun _ ht => (hd.clears hs hk ht).test hc hφ.lap_cont.continuousOn
  have h := (hd.heat.test ha hab (φ := fun _ => φ) (hφ.diff.comp contDiff_snd)
    sub hc (fun _ _ h => hφ.out h) (fun _ => hφ.nonneg)).2.2
  have shrink (f : ℂ → ℝ) (hf : ∀ z ∉ canvas m K, f z = 0) :
      (∫ z in canvas m s, f z) = ∫ z in canvas m K, f z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      hf z (fun h => hz (sub h))), setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have avg (t) (ht : 0 ≤ t) :
      p.avg (D t) x = ∫ z in canvas m s, (D t ∘ m.c) z * (φ z * m.w z) := by
    rw [hd.avg_eq hs hk p hx.self_of_nhds ht,
      shrink _ (by intros; rw [hφ.out ‹_›, zero_mul, mul_zero])]
    apply setIntegral_congr_fun hc.measurableSet
    intro z hz; beta_reduce; rw [e (coordinateImage_source hz)]; rfl
  rw [avg _ ha,avg _ (ha.trans hab)]
  refine h.trans_eq (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hab]
  intro t ht
  beta_reduce
  rw [lap t (ha.trans ht.1)]
  simp only [rhs, deriv_const',zero_mul,add_zero]
  exact shrink _ (fun _ hz => by rw [hφ.lap_out hc hz,mul_zero])

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
