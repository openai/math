module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.FieldClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatClipping
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.GradientArea

-- Need Heat.Clip.fraction (~32 lines substantive), as in SurfaceEnergy.Well.Surge.

/-!
# Revetment for the seawall

Witnesses to lower semicontinuity under measurement on compacta.
Towards reading cost conventions together, *Arithmetic estimates* L7752 etc.

 As in *Arithmetic estimates* C.21, clip in order to
test against the lower semicontinuity for uniform distance. But
to get lower semicontinuity at a **Hölder** map, do clipping
around a Lipschitz approximant. See also `Heat.Slice` for
a local Lipschitz version with explicit truncated loss.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactSurfaceBounds

open Set MeasureTheory Filter SurfaceEnergy FieldRecovery OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ENNReal unitInterval

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X] [Nonempty X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [MeshCosts.Wash.{u}] [MeshCosts.CuspComparison.{u}] [PairedData.{u}]
  {B : Form X}

private lemma clip [CompactSpace S]
    (hB : B.Valid) {f g : S → X} (hf : Lip f) (hg : Lip g) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : S → X, Lip a ∧ (∀ x, dist (a x) (g x) ≤ δ) ∧
      cost a ≤ cost f + B.bill id g {x | δ ≤ dist (f x) (g x)} := by
  -- As in Heat.Clip and SurfaceEnergy.Well.DiskData (adapting a few lines)
  obtain ⟨s,hs,sz,eq,near⟩ := Heat.Clip.fraction hd
  let t := s ∘ gap f g
  have ht : Lip t := (gap_lip hf hg).thenLocal hs
  let a := meet f g t
  have ha : Lip a := meet_lip hf hg ht
  refine ⟨a,ha,fun x => ?_,?_⟩
  · rw [show a x = chord _ _ _ from rfl, dist_chord_right]
    exact near (gap f g x)

  let b := meet g f t
  have hb : Lip b := meet_lip hg hf ht
  have contract : due a + due b ≤ due f + due g := by
    refine PairedData.closed.contract hf hg ht ?_
    intro x y
    simp only [signed, t, Function.comp_apply, eq, dist_sub_left]
    simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (gap f g x - δ) (gap f g y - δ)
  have conv (h : S → X) (hl : Lip h) :
      ENNReal.ofReal (due h) = cost h :=
    ENNReal.ofReal_toReal (PairedData.closed.finite hl)
  have both := ENNReal.ofReal_le_ofReal contract
  rw [ENNReal.ofReal_add, ENNReal.ofReal_add, conv _ ha, conv _ hb, conv _ hf, conv _ hg] at both
  rotate_left
  all_goals try exact ENNReal.toReal_nonneg

  let K := {x | δ ≤ dist (f x) (g x)}
  have cl : IsClosed K := isClosed_le continuous_const (gap_lip hf hg).continuous
  have e : EqOn b g Kᶜ := by
    intro x h
    change ¬ δ ≤ gap f g x at h
    have z : t x = 0 := sz _ (not_le.mp h).le
    simp [b, meet, z]
  -- Resonance bookkeeping as in HodgeBounds.Fee.Glint (`swap`).
  have spent : B.bill id g Kᶜ ≤ cost b := by
    rw [← hB.closed _ hb, ← Measure.restrict_apply_self, ← resonance_bill hB.toLocal hg hb
      cl.measurableSet.compl (fun _ h => e.eventuallyEq_of_mem
        (cl.isOpen_compl.mem_nhds h)), Measure.restrict_apply_self]
    exact measure_mono (subset_univ _)
  have tot := (measure_add_measure_compl cl.measurableSet).trans (hB.closed _ hg)
  apply ENNReal.le_of_add_le_add_right (PairedData.closed.finite hb)
  apply both.trans
  rw [← tot,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl spent)

variable [ExistenceOfSamples.{u}]

lemma revet [CompactSpace S]
    (hB : B.Valid) {f : S → X} (hf : Continuous f)
    {r : ℝ≥0∞} (hr : r < cost f) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ (g : S → X), Lip g → (∀ x, dist (f x) (g x) < δ) →
      ∀ h, Lip h → r < cost h + B.bill id g {x | δ ≤ dist (h x) (f x)} := by
  -- Uniform lower semicontinuity as in former Heat.Slice; refactored common lemma.
  let w : C(S,X) := ⟨f,hf⟩
  obtain ⟨d,hd,lo⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ExistenceOfSamples.lsc w r hr)
  refine ⟨d/4, by positivity,fun g hg near h hh => ?_⟩
  obtain ⟨a,ha,close,bound⟩ := clip hB hh hg (half_pos hd)
  have inball : (⟨a,ha.continuous⟩ : C(S,X)) ∈ Metric.closedBall w d := by
    apply Metric.mem_closedBall.mpr
    refine (ContinuousMap.dist_le hd.le).mpr fun x => ?_
    change dist (a x) (f x) ≤ d
    linarith only [dist_triangle_right (a x) (f x) (g x), hd, close x, near x]
  have lower : r < cost a := lo (a := (⟨a,ha.continuous⟩ : C(S,X))) inball
  refine lower.trans_le (bound.trans (add_le_add le_rfl (measure_mono ?_)))
  intro x hx
  change d/2 ≤ dist (h x) (g x) at hx
  change d/4 ≤ dist (h x) (f x)
  linarith only [hx, near x, dist_triangle (h x) (f x) (g x)]

variable [FieldRecovery.Spray.{u}]

private lemma barrier [CompactSpace S]
    (hB : B.Valid) {f : S → X} (hf : Hold f)
    {r : ℝ≥0∞} (hr : r < cost f) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ (g : S → X), Lip g ∧
      ∀ h, Lip h → r < cost h + B.bill id g {x | δ ≤ dist (h x) (f x)} := by
  obtain ⟨d,hd,lo⟩ := revet hB hf.continuous hr
  obtain ⟨u,l,lim,_⟩ := FieldRecovery.Spray.recover (Crew.bot _) hf
  obtain ⟨n,near⟩ := (Metric.tendstoUniformly_iff.mp lim d hd).exists
  exact ⟨d,hd,u n,l n,lo _ (l n) near⟩

omit [MeshCosts.Wash] [MeshCosts.CuspComparison] [PairedData] [ExistenceOfSamples] [FieldRecovery.Spray] in
private lemma detect {D : Dye S} {μ : Measure S} [IsFiniteMeasure μ]
    (h : D.LocalMeasureDensity id μ) (g : ConformalMetric S) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ K : Set S, IsCompact K ∧ ∃ a : ℝ≥0∞, 0 < a ∧
      ∀ s, g.area (s ∩ K) < a → μ s ≤ ε := by
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have ac := dye_ac h g
  have e := (ENNReal.half_pos he.ne').ne'
  obtain ⟨K,_,cp,small⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) e
  obtain ⟨a,ha,f⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ.lintegral_rnDeriv_lt_top g.area).ne e
  refine ⟨K,cp,a,ha,fun s h => ?_⟩
  have lt := f _ h
  rw [Measure.setLIntegral_rnDeriv ac] at lt
  rw [← measure_inter_add_sdiff s cp.measurableSet]
  exact (add_le_add lt.le ((measure_mono (sdiff_subset_sdiff (subset_univ _) le_rfl)).trans
    small.le)).trans_eq (ENNReal.add_halves _)

lemma threshold (hB : B.Valid) (c : Cap S) {F : c.X → X}
    (hf : Hold F) {r : ℝ≥0∞} (hr : r < cost F) (g : ConformalMetric S) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ K : Set S, IsCompact K ∧ ∃ a : ℝ≥0∞, 0 < a ∧
      ∀ H, Lip H →
        g.area ({x | δ ≤ dist (H (c.ι x)) (F (c.ι x))} ∩ K) < a → r < cost H := by
  borelize c.X
  obtain ⟨r',h1,h2⟩ := exists_between hr
  obtain ⟨ε,e,eq⟩ := exists_pos_add_of_lt h1
  obtain ⟨δ,hd,G,l,lower⟩ := barrier hB hf h2
  have li := l.comp_hol c.hol
  have fee := MeshCosts.Wash.bills hB.toLocal
  have here {s} (m : MeasurableSet s) :=
    Pour.here c hB.toLocal l li m fun _ _ => EventuallyEq.rfl
  have := (fee.hasPasteId l).2
  have : IsFiniteMeasure (B.bill id (G ∘ c.ι)) :=
    ⟨(here MeasurableSet.univ).symm.trans_lt (measure_lt_top _ _)⟩
  obtain ⟨K,cp,a,ha,m⟩ := detect (fee.hasPasteId li).1.tints g e
  refine ⟨δ,hd,K,cp,a,ha,fun H lh h => ?_⟩
  by_contra! high
  have obs := lower _ lh
  rw [← eq, here (measurableSet_le measurable_const
    (lh.continuous.dist hf.continuous).measurable)] at obs
  exact obs.not_ge (add_le_add high (m _ h))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactSurfaceBounds
