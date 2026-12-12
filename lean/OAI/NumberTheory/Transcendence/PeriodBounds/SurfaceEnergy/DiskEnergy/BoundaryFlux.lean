module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductsAndCollars
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.AngularFlux

/-!
# Water supply

Boundary and rim estimates. Assembly steps for Water and CollarFlux.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open OAI.Analysis.Harmonic
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

@[simp] theorem flux_const {X : Type*} [MetricSpace X] [Space X] (x y : X) (p : Port S) :
    flux (fun _ => x) p x y = 0 := by
  have e : force (fun _ => x) p x y = fun _ => 0 := by
    funext z
    unfold force
    simp only [dist_comm _ x, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add,
      sub_self, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  simp [flux,e]

universe u
variable {ι κ : Type} {P : ι → Port S} {Q : κ → Port T}
  [IsSurface S] [CompactSpace S] [Finite ι] [IsSurface T] [CompactSpace T] [Finite κ]

section
variable [MeromorphicJets.ImmersionExistence] {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X]
  {a : ι → X} {b : κ → X} {f : S → X} {g : T → X}
  {i : ι} {j : κ} {w : ℝ}

theorem Filled.flux_compare (hf : Filled P a f) (hp : Legal P) (hq : Legal Q)
    (hg : Filled Q b g) (hw : Width P i w) (hw' : Width Q j w) (he : a i = b j)
    {M : ℝ} (hm : ∀ z, dist (f ((P i).read w z)) (g ((Q j).read w z)) ≤ M) (y : X) :
    |flux f (P i) (a i) y - flux g (Q j) (b j) y| ≤
      2 * Real.pi * dist (a i) y * M / w := by
  refine (rim_flux hp hq hf hg hw hw' he y).trans ?_
  have k := integral_mono
    (loop_integrable ((hf.continuous.comp (hw.continuous_rim le_rfl)).dist
      (hg.continuous.comp (hw'.continuous_rim le_rfl)))) (integrable_const M) hm
  simp at k
  have := hw.pos
  exact (mul_le_mul_of_nonneg_left k (show 0 ≤ dist (a i) y * (2 * Real.pi / w) by positivity)).trans_eq (by ring)

theorem Filled.flux_bound (hf : Filled P a f) (hp : Legal P)
    (hw : Width P i w) {M : ℝ} (hm : ∀ z, dist (a i) (f ((P i).read w z)) ≤ M) (y : X) :
    |flux f (P i) (a i) y| ≤ 2 * Real.pi * dist (a i) y * M / w := by
  simpa using (filled_const (a i)).flux_compare hp hp hf hw hw rfl hm y

variable (X) [Nonempty X]
theorem Legal.supply (hp : Legal P) : PriceExtension P X where
  solve := hp.filled
  ball := hp.ball
  twist hf := hf.twist hp
  unique hf := hf.unique hp
  compare hf := hf.compare hp
  max hf := hf.max hp
  lip hf := hf.lip hp
  natural _ _ _ _ _ hf := hf.natural hp
  mem hf := hf.mem hp
  force_continuous hf i := (hf.land hp i).force_continuous
  speed_continuous hf i := (hf.land hp i).speed_continuous
  force_limit hf := hf.force_limit hp
  speed_limit hf i := (hf.land hp i).speed_limit
  flux_bound hf := hf.flux_bound hp
  flux_compare hf _ _ _ _ _ _ _ _ hq _ _ hg _ _ _ hw hw' α ha hi he _ hm y := by
    simpa only [Function.comp_apply, flux.map hi, hi.dist_eq] using
      (hf.map ha).flux_compare hp hq hg hw hw' he hm (α y)

end

theorem Water.of_prerequisites [MeromorphicJets.ImmersionExistence] : Water.{u} where
  supply hP X := by intros; exact hP.supply X
  calm hp := by
    obtain ⟨h,C,hh,hc,H⟩ := hp.harbors.{u}
    exact ⟨h,C,hh,hc,fun r hr => ⟨(H r hr).outer,(H r hr).calm⟩⟩
  equi hp t z hz := by
    obtain ⟨C,hc,k,hk,H⟩ := hp.equi.{u} t hz
    exact ⟨C,hc,k,hk,by intros X _ _ _ _ _; exact H⟩

section
variable [MeromorphicJets.ImmersionExistence]
theorem rim_influx (hp : Legal P)
    {a : ι → ℝ} {f : S → ℝ} (hf : Filled P a f)
    {i : ι} {w : ℝ} (hw : Width P i w) :
    influx P a i = 2 * Real.pi / w * ∫ z, (f ((P i).read w z) - a i) ∂OAI.Analysis.Harmonic.circleMeasure := by
  have h := hp.filled a
  rw [influx, rim_real hp h hw, add_sub_cancel_left, one_mul]
  congr 2
  exact funext fun z => congrArg (· - a i) (h.unique hp hf (hw.read_bay le_rfl z))

theorem real_flux (hp : Legal P) {a : ι → ℝ} {f : S → ℝ} (hf : Filled P a f)
    (i : ι) (y : ℝ) : flux f (P i) (a i) y = (y - a i) * influx P a i := by
  obtain ⟨_,hp',H⟩ := hp.buffer
  have h := H.width hp' i
  rw [rim_real hp hf h, rim_influx hp hf h]

end

theorem CollarFlux.of_prerequisites [MeromorphicJets.ImmersionExistence] : CollarFlux.{u} where
  rim_influx hp := SurfaceEnergy.rim_influx hp
  rim_flux hp := by
    intros T _ _ _ _ κ _ Q hq X _ _ _ _ _
    exact fun hf hg => SurfaceEnergy.rim_flux hp hq hf hg

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
