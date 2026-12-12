module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.BoundaryFlux
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv

/-!
# Fee basics

From circle submean to chord convexity and supporting slopes.
Then local Lipschitz estimates. Builds on `PeriodRelations` (including
adapting WHolo.psh₂ to tuples). Compare IteratedPeriods Perforator profile
convexity arguments; here we already have annulus chords
and can just use three circles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {P : ι → Port S} {X : Type*} [MetricSpace X] [WSpace X]
  {g : (ι → X) → ℝ}

def OnLoops (g : (ι → X) → ℝ) : Prop :=
  ∀ u : ι → C(Circle, X), g (fun i => wCenter (u i)) ≤
    ∫ z, g (fun i => u i z) ∂OAI.Analysis.Harmonic.circleMeasure

theorem OnLoops.psh (h : OnLoops g)
    {s : Set ℂ} {f : ι → ℂ → X} (hf : ∀ i, WHolo (f i) s)
    (hc : ContinuousOn (fun z => g (fun i => f i z)) s) :
    Subharmonic (fun z => g (fun i => f i z)) s := by
  refine OAI.Analysis.Harmonic.Subharmonic.of_le hc ?_
  intro a r hr ha
  let φ (z : ℂ) := a + (r:ℂ)*z
  have hm : MapsTo φ (closedBall 0 1) s := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    apply ha
    unfold φ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left,
       norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  have hφ : ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) := by
    constructor <;> unfold φ <;> fun_prop
  let u (i : ι) : C(Circle, X) :=
    ⟨_, ((hf i).continuousOn.comp hφ.1 hm).comp_continuous continuous_subtype_val
      (fun z => sphere_subset_closedBall z.prop)⟩
  specialize h u
  rw [funext (fun i => (hf i).center φ hφ hm (u i) (fun _ => rfl)),
      show φ 0 = a by simp [φ]] at h
  rw [OAI.Analysis.Harmonic.avg_eq_integral]
  exact h

variable [Space X]

theorem OnLoops.slide_le (h : OnLoops g)
    (a b : ι → X) (hc : ContinuousOn (fun s => g (slide a b s)) I)
    {t : ℝ} (ht : t ∈ I) :
    g (slide a b t) ≤ (1 - t) * g a + t * g b := by
  let A := closedBall (0 : ℂ) (Real.exp 1) \ ball 0 1
  let r (z : ℂ) := Real.log ‖z‖
  have lo {z} (hz : z ∈ A) : 1 ≤ ‖z‖ := by simpa using hz.2
  have hr : WHolo r A := weakHarmonic_iff_wHolo.mp (weakHarmonic_log fun _ hz =>
    norm_pos_iff.mp (one_pos.trans_le (lo hz)))
  have hm : MapsTo r A I := fun _ hz =>
    ⟨Real.log_nonneg (lo hz), (Real.log_le_iff_le_exp (one_pos.trans_le (lo hz))).mpr
      (by simpa using hz.1)⟩
  have hp : Subharmonic (fun z => g (slide a b (r z))) A :=
    h.psh (fun i => wholo_chord (a i) (b i) hr hm) (hc.comp hr.continuousOn hm)
  let z : ℂ := Real.exp t
  have nz : ‖z‖ = Real.exp t := by simp [z]
  have hz : z ∈ A := by simp [A,nz,ht.1,ht.2]
  have k := hp.three_circles one_pos (g a) (g b - g a) 0
    (by simp; intro x hx; simp [r,hx]) (by simp; intro x hx; simp [r,hx]) z hz
  simp [r,nz] at k
  exact k.trans_eq (by ring)

omit [WSpace X] in
theorem slide_affine (a b : ι → X) {x y t : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (ht : t ∈ I) :
    slide a b ((1-t)*x+t*y) = slide (slide a b x) (slide a b y) t := by
  have e := Icc.coe_convexComb (step x) (step y) (step t)
  rw [coe_step hx, coe_step hy, coe_step ht] at e
  ext i
  rw [← e, slide, step_val, chord_convexComb]
  rfl

theorem OnLoops.convex (h : OnLoops g)
    (hc : ∀ a b, ContinuousOn (fun s => g (slide a b s)) I) (a b : ι → X) :
    ConvexOn ℝ I (fun s => g (slide a b s)) := by
  refine ⟨convex_Icc .., fun x hx y hy s t hs ht e => ?_⟩
  have ht' : t ∈ I := ⟨ht, by linarith⟩
  beta_reduce
  rw [smul_eq_mul, smul_eq_mul, show s = 1 - t by linarith, slide_affine a b hx hy ht']
  exact h.slide_le _ _ (hc _ _) ht'

namespace Rates
variable {J : (ι → Port S) → (ι → X) → ℝ}

theorem loops (h : Rates P J) : OnLoops (J P) := h.average

theorem convex (h : Rates P J) (a b : ι → X) :
    ConvexOn ℝ I (fun s => J P (slide a b s)) :=
  h.loops.convex (h.cont h.solve) _ _

theorem chord (h : Rates P J) (a b : ι → X) (t : I) :
    J P (fun i => CAT.chord (a i) (b i) t) ≤ (1-(t:ℝ))*J P a + t*J P b := by
  rw [← show slide a b t = fun i => CAT.chord (a i) (b i) t by ext; simp [slide]]
  exact h.loops.slide_le a b (h.cont h.solve a b) t.prop

theorem support (h : Rates P J) {a : ι → X} {f : S → X} (hf : Filled P a f)
    (b : ι → X) :
    J P a - J P b ≤ ∑' i, flux f (P i) (a i) (b i) := by
  rw [← neg_le_neg_iff, neg_sub]
  simpa [slope_def_field] using (h.convex a b).le_slope_of_hasDerivWithinAt_Ioi
    (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩) (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩)
    zero_lt_one ((h.value a b hf).mono Ioi_subset_Ici_self)

theorem nonneg [Nonempty X] (h : Rates P J) (b : ι → X) : 0 ≤ J P b := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa [h.const] using h.support (filled_const x) b

variable [IsSurface S] [CompactSpace S] [Finite ι] [MeromorphicJets.ImmersionExistence]
  [CompleteSpace X] [DiskSpace X] {a b : ι → X} {D w : ℝ}

theorem diff (h : Rates P J) (hp : Legal P) (hw : ∀ i, Width P i w)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (b : ι → X) :
    J P a - J P b ≤ (2 * Real.pi * D / w) * ∑' i, dist (a i) (b i) := by
  let := Fintype.ofFinite ι
  obtain ⟨_,hf⟩ := h.solve a
  refine (h.support hf b).trans ?_
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  exact (hf.flux_bound hp (hw i) (fun z =>
    (dist_comm ..).le.trans (hf.max hp (fun j => ha j i) _ ((hw i).read_bay le_rfl z))) _).trans_eq
    (by ring)

theorem lip (h : Rates P J) (hp : Legal P) (hw : ∀ i, Width P i w)
    (ha : ∀ i j, dist (a i) (a j) ≤ D) (hb : ∀ i j, dist (b i) (b j) ≤ D) :
    |J P a - J P b| ≤ (2 * Real.pi * D / w) * ∑' i, dist (a i) (b i) :=
  abs_sub_le_iff.mpr ⟨h.diff hp hw ha b, by simpa [dist_comm] using h.diff hp hw hb a⟩

theorem continuous (h : Rates P J) (hp : Legal P) : Continuous (J P) := by
  obtain ⟨w, hw, hw'⟩ := hp.buffer
  refine continuous_iff_continuousAt.mpr fun a => ?_
  obtain ⟨d,-,ha⟩ := diameter_bound a
  have hb : ∀ᶠ b in 𝓝 a, ∀ i j, dist (b i) (b j) ≤ d + 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (((continuous_apply i).dist (continuous_apply j)).tendsto a).eventually
        (ge_mem_nhds ((ha i j).trans_lt (lt_add_one _)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Real.dist_eq]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (hb.mono fun b k => h.lip hp (hw'.width hw) k hb.self_of_nhds) ?_
  have ha' : Continuous (fun b : ι → X => (2 * Real.pi * (d+1) / w) * ∑' i, dist (b i) (a i)) := by
    let := Fintype.ofFinite ι
    simp_rw [tsum_fintype]
    fun_prop
  simpa using ha'.tendsto a

theorem psh (h : Rates P J) (hp : Legal P) {s : Set ℂ} {f : ι → ℂ → X}
    (hf : ∀ i, WHolo (f i) s) :
    Subharmonic (fun z => J P (fun i => f i z)) s :=
  h.loops.psh hf ((h.continuous hp).comp_continuousOn
    (continuousOn_pi.mpr fun i => (hf i).continuousOn))

end Rates

theorem Rates.box_wide {r : ι → ℝ} {J : (ι → Port S) → (ι → X) → ℝ}
    (h : Rates (widen P r) J) (a : ι → X) :
    ConvexOn ℝ (Iic r) (fun x => J (widen P x) a) := by
  refine ⟨convex_Iic _, fun x hx y hy s t hs ht e => ?_⟩
  obtain rfl : s = 1 - t := by linarith
  have k :
      J (widen (widen P r) ((1-t) • (x-r) + t • (y-r))) a ≤
        (1-t) * J (widen (widen P r) (x-r)) a + t * J (widen (widen P r) (y-r)) a :=
    h.box a _ _ (sub_nonpos.mpr hx) (sub_nonpos.mpr hy) ⟨t, ht, by linarith⟩
  rw [widen_widen, widen_widen, widen_widen,
    add_sub_cancel, add_sub_cancel,
    show r + ((1-t) • (x-r) + t • (y-r)) = (1-t) • x + t • y by module] at k
  exact k

variable [IsSurface S] [CompactSpace S] [Finite ι] [PureSpace X] [Nonempty X]

theorem Legal.rates (hp : Legal P) (X : Type*) [MetricSpace X] [WSpace X] [Space X]
    [PureSpace X] [Nonempty X] : Rates P (fee (X := X)) :=
  PureSpace.rates hp

theorem Legal.levels (hp : Legal P) (a : ι → X) :
    ContinuousAt (fun r => fee (widen P r) a) 0 := by
  obtain ⟨d,hd,h⟩ := hp.buffer
  change Legal (widen P (fun _ => d)) at h
  let := Fintype.ofFinite ι
  refine ((h.rates X).box_wide a).continuousOn_interior.continuousAt
    (interior_mem_nhds.mpr ?_)
  exact eventually_all.mpr fun i => ((continuous_apply i).tendsto 0).eventually (ge_mem_nhds hd)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
