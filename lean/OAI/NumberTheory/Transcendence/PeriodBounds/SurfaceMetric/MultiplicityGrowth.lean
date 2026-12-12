module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes

/-!
# Area and multiplicity growth on the model

A covering induction gives at most exponential ball growth for any
measure uniformly bounded at one scale. We apply this both to area
and to counting a single orbit. The latter controls multiplicities
even over fibers where the injectivity radius is small.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
open Set Filter Metric MeasureTheory Topology
open scoped ENNReal

namespace QuotientMetricDescent
attribute [local instance] connected proper

variable {k : Kind}

lemma motion (x y : k.Plane) :
    ∃ e : k.Plane ≃ᵢ k.Plane, Hol e ∧ e x = y := by
  obtain ⟨φ, hf, hs, hi, he, -⟩ := move x y
  exact ⟨⟨Equiv.ofBijective φ ⟨hi.injective, hs⟩, hi⟩, hf, he⟩

lemma covering (o : k.Plane) {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset k.Plane, ∀ (x : k.Plane) (R : ℝ), 4*s ≤ R →
      ∃ φ : k.Plane → k.Plane, closedBall x R ⊆ ⋃ a ∈ F, closedBall (φ a) (R-s) := by
  obtain ⟨F, -, fin, cov⟩ := (isCompact_closedBall o (2*s)).finite_cover_balls hs
  refine ⟨fin.toFinset, fun x R hR => ?_⟩
  obtain ⟨e, -, ex⟩ := motion o x
  refine ⟨e, fun y hy => ?_⟩
  obtain ⟨l, hl, hx, hy'⟩ := line x y
  obtain ⟨z, hz⟩ := e.surjective (l (2*s))
  have hzo : z ∈ closedBall o (2*s) := by
    rw [mem_closedBall, ← e.dist_eq, ex, hz, ← hx, hl.dist_eq, Real.dist_eq,
      sub_zero, abs_of_pos (by positivity)]
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (cov hzo)
  refine mem_iUnion₂.mpr ⟨a, fin.mem_toFinset.mpr ha, ?_⟩
  rw [mem_closedBall, dist_comm] at hy
  have h : dist y (e z) ≤ R - 2*s := by
    rw [hz, ← hy', hl.dist_eq, Real.dist_eq, abs_le]
    constructor
    · linarith only [hR, dist_nonneg (x := x) (y := y)]
    · linarith only [hy]
  rw [mem_ball, ← e.dist_eq] at hza
  exact mem_closedBall.mpr ((dist_triangle _ (e z) _).trans (by linarith only [h, hza]))

lemma growth (μ : Measure k.Plane) {r : ℝ} (hr : 0 < r)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (h : ∀ x, μ (closedBall x r) ≤ M) :
    ∃ a b : ℝ, ∀ x R, 0 ≤ R →
      μ (closedBall x R) ≤ ENNReal.ofReal (Real.exp (a*R + b)) := by
  let s := r/4
  have hs : 0 < s := by unfold s; positivity
  have sr : 4*s = r := by unfold s; ring
  obtain ⟨F, hF⟩ := covering (Classical.ofNonempty : k.Plane) hs
  let a : ℝ := F.card / s
  have ha : 0 ≤ a := by unfold a; positivity
  let b := M.toReal
  have base (x : k.Plane) {R} (hR : 0 ≤ R) (hr' : R ≤ r) :
      μ (closedBall x R) ≤ ENNReal.ofReal (Real.exp (a*R + b)) := by
    apply (measure_mono (closedBall_subset_closedBall hr')).trans
    apply (h x).trans
    rw [← ENNReal.ofReal_toReal hM]
    exact ENNReal.ofReal_le_ofReal ((show b ≤ a*R + b + 1 by
      linarith only [mul_nonneg ha hR]).trans (Real.add_one_le_exp _))
  refine ⟨a, b, fun x R hR => ?_⟩
  obtain ⟨n, hn⟩ := Archimedean.arch R hs
  induction n generalizing x R with
  | zero =>
    rw [zero_smul] at hn
    exact base x hR (hn.trans hr.le)
  | succ n ih =>
    rcases le_total R r with hsmall|hlarge
    · exact base x hR hsmall
    obtain ⟨φ, hφ⟩ := hF x R (sr.trans_le hlarge)
    rw [succ_nsmul] at hn
    apply ((measure_mono hφ).trans (measure_biUnion_finset_le _ _)).trans
    apply (Finset.sum_le_sum (fun i _ => ih (φ i) (R-s) (by
      linarith only [sr, hlarge, hs]) (sub_le_iff_le_add.mpr hn))).trans
    have e : a*R + b = F.card + (a*(R-s) + b) := by unfold a; field_simp; ring
    rw [Finset.sum_const, nsmul_eq_mul, e, Real.exp_add (F.card : ℝ),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply mul_le_mul_left
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _))

lemma volume_bound {h} (hh : Fits k id h) :
    ∃ a b : ℝ, ∀ x R, 0 ≤ R →
      h.area (closedBall x R) ≤ ENNReal.ofReal (Real.exp (a * R + b)) := by
  inhabit k.Plane
  refine growth h.area zero_lt_one
    ((isCompact_closedBall (default : k.Plane) 1).measure_lt_top (μ := h.area)).ne fun x => ?_
  obtain ⟨e, he, hxe⟩ := motion default x
  rw [← hxe, ← e.image_closedBall]
  exact ((isom_pull hh he e.isometry).area_image he e.toHomeomorph.isLocalHomeomorph
    measurableSet_closedBall e.injective.injOn).le

variable [Hull] [Keel]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] {p : k.Plane → S}

open OAI.NumberTheory.Transcendence.Exponential.Flow

omit [Hull] [Keel] in
lemma fiber_count (hp : Model k p) (y : S) (s : Set k.Plane) (hs : MeasurableSet s) :
    CountLift.fiber p y s = ((s ∩ p ⁻¹' {y}).encard : ℝ≥0∞) := by
  rw [CountLift.fiber, Measure.restrict_apply hs, Measure.count_apply]
  exact hs.inter ((isClosed_singleton.preimage hp.cover.continuous).measurableSet)

lemma orbit_growth (hp : Model k p) (x : k.Plane) :
    ∃ a b : ℝ, ∀ z R, 0 ≤ R →
      CountLift.fiber p (p x) (closedBall z R) ≤ ENNReal.ofReal (Real.exp (a*R + b)) := by
  obtain ⟨u, ou, xu, inj⟩ := hp.cover.isLocalHomeomorph.isLocallyInjective x
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds xu)
  refine growth _ (show 0 < r/3 by positivity)
    (M := (1 : ℕ∞)) (by simp) fun z => ?_
  rw [fiber_count hp _ _ measurableSet_closedBall, ENat.toENNReal_le,
    encard_le_one_iff_subsingleton]
  rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩
  obtain ⟨γ, ex⟩ := (Hull.model_reg hp).transitive (show p a = p x from ea)
  have near : dist (γ.val b) x < r := by
    rw [← ex, (Keel.deck_iso hp γ).dist_eq]
    rw [mem_closedBall] at ha hb
    linarith only [ha, hb, hr, dist_triangle_right b a z]
  apply γ.val.injective
  rw [ex]
  exact (inj (hru near) xu ((deck_act γ b).trans eb)).symm

lemma fiber_transfer (hp : Model k p) (x : k.Plane) (y : S) (R : ℝ) :
    CountLift.fiber p y (closedBall x R) ≤
      CountLift.fiber p (p x) (closedBall x (2*R)) := by
  rw [fiber_count hp _ _ measurableSet_closedBall,
    fiber_count hp _ _ measurableSet_closedBall, ENat.toENNReal_le]
  rcases (closedBall x R ∩ p ⁻¹' {y}).eq_empty_or_nonempty with e | ⟨o, ho, eo⟩
  · simp [e]
  have ex (z) (hz : z ∈ p ⁻¹' {y}) : ∃ γ : deck p, γ.val o = z :=
    (Hull.model_reg hp).transitive ((show p o = y from eo).trans
      (show p z = y from hz).symm)
  choose! γ hγ using ex
  refine encard_le_encard_of_injOn (f := fun z => (γ z).val x) ?_ ?_
  · rintro z ⟨hz, ez⟩
    refine ⟨?_, deck_act _ _⟩
    rw [mem_closedBall] at hz ho ⊢
    have h := (Keel.deck_iso hp (γ z)).dist_eq o x
    rw [hγ z ez] at h
    linarith only [hz, ho, h, dist_triangle_left ((γ z).val x) x z]
  · intro a ha b hb e
    have h := Hull.deck_ext (Hull.model_reg hp) e
    exact (hγ a ha.2).symm.trans (by rw [h]; exact hγ b hb.2)

-- Like SurfaceMetric.Tint.countLift_map, but with a restriction.
lemma map_bound [MeasurableSpace S] [BorelSpace S] {g h}
    (hp : Model k p) (hg : Fits k p g) (hh : Fits k id h) (x : k.Plane) :
    ∃ a b : ℝ, ∀ R, 0 ≤ R →
      (h.area.restrict (closedBall x R)).map p ≤ ENNReal.ofReal (Real.exp (a*R + b)) • g.area := by
  obtain ⟨a, b, hbound⟩ := orbit_growth hp x
  refine ⟨a*2, b, fun R hR => Measure.le_iff.mpr fun s hs => ?_⟩
  have LH := hp.cover.isLocalHomeomorph
  have m := hp.cover.continuous.measurable
  have hm := (m hs).inter (measurableSet_closedBall (x := x) (ε := R))
  rw [Measure.map_apply m hs, Measure.restrict_apply (m hs),
    (Keel.pull hg hh).area_eq hp.hol LH, CountLift.lift_apply (countLift_split LH) _ hm,
    Measure.smul_apply, smul_eq_mul, ← setLIntegral_const, ← lintegral_indicator hs]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, mul_assoc]
    exact (measure_mono inter_subset_right).trans
      ((fiber_transfer hp x y R).trans (hbound x _ (by positivity)))
  · rw [fiber_count hp y _ hm,
      show (p ⁻¹' s ∩ closedBall x R) ∩ p ⁻¹' {y} = ∅ by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro z ⟨⟨hz, -⟩, ez⟩
        change p z = y at ez
        exact hy (ez ▸ (show p z ∈ s from hz))]
    simp

end QuotientMetricDescent

public theorem QuotientMetricLaws.of_prerequisites [Hull] [Keel] : QuotientMetricLaws where
  coord k := by
    obtain ⟨c, ct, hc⟩ := QuotientMetricDescent.tile k
    exact ⟨c, ct, congrFun hc⟩
  disk := QuotientMetricDescent.disk
  move := ⟨2, by norm_num, QuotientMetricDescent.move⟩
  volume := QuotientMetricDescent.volume_bound
  map_le := QuotientMetricDescent.map_bound
  aperture := Axis.aperture

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
