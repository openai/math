module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds

/-!
# Estimates on balls

Depth regularity testing by inequalities involving only pairwise distances
of values, closed in those distances. Growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [TopologicalSpace T] {X : Type*} [PseudoMetricSpace X]

namespace ConformalMetric

omit [IsSurface S] in
theorem BondDomination.min {g : ConformalMetric S} {p : T → S} {x : T} {K : ℝ}
    {a b : T → ℝ} (ha : g.BondDomination p a x K) (hb : g.BondDomination p b x K) :
    g.BondDomination p (fun t => min (a t) (b t)) x K :=
  (ha.pair hb).nonexp (F := fun z => Min.min z.1 z.2)
    (fun _ _ => abs_min_sub_min_le_max ..)

/-- Local Lipschitz bound through a ball gives a sharp distance bound
from its center to interior points. Uses a cone test function to
get global control. -/
theorem dist_le_in [PreconnectedSpace S] {g : ConformalMetric S}
    {f : S → X} {x y : S} {K R : ℝ}
    (hf : ∀ z, g.d x z ≤ R → g.BondDomination id f z K)
    (hK : 0 < K) (h : g.d x y < R) :
    dist (f x) (f y) ≤ K * g.d x y := by
  let := g.metricSpace
  let G (z : S) := K * (R - dist x z)
  have hG (z) : g.BondDomination id G z K := by
    refine Tilt.of_le (Eventually.of_forall fun p => ?_) (fun _ => g.d_nonneg ..)
    rw [Real.dist_eq]
    simp only [G, ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos hK]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    rw [abs_sub_comm, dist_comm x _, dist_comm x _]
    exact abs_dist_sub_le ..
  let H (z : S) := min (dist (f z) (f y)) (G z)
  have hH (z) : g.LipAt H z K := by
    rw [← tension_id]
    rcases le_or_gt (dist x z) R with hz | hz
    · exact ((hf _ hz).nonexp (F := fun p => dist p (f y))
        (fun _ _ => abs_dist_sub_le ..)).min (hG z)
    · refine (hG z).congr .rfl ?_
      filter_upwards [((continuous_const (y := x)).dist continuous_id).continuousAt
        (lt_mem_nhds hz)] with w hw
      exact (min_eq_right ((mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hw.le)).trans
        dist_nonneg)).symm
  have hy : H y = 0 := by
    have : 0 ≤ G y := mul_nonneg hK.le (sub_nonneg.mpr h.le)
    simpa only [H,dist_self] using min_eq_left this
  have u := dist_le hH x y
  rw [hy,Real.dist_eq,sub_zero] at u
  refine (min_le_iff.mp ((le_abs_self (H x)).trans u)).resolve_right (not_le.mpr ?_)
  simpa [G] using mul_lt_mul_of_pos_left h hK

end ConformalMetric

namespace Depth

/-- Test relation: x,y lift simultaneously in a local section covering
a ball, on which a given bound holds. -/
def ControlledPathLift (r : Depth S) (g : ConformalMetric S) (p : T → S) (x y : T) (K : ℝ) : Prop :=
  0 < K ∧ ∃ (e : S → T) (R : ℝ), e (p x) = x ∧ e (p y) = y ∧ g.d (p x) (p y) < R ∧
    ∀ z, g.d (p x) z ≤ R → ContinuousAt e z ∧ p ∘ e =ᶠ[𝓝 z] id ∧ r.bound g z ≤ K

section Connected

variable [PreconnectedSpace S] {g : ConformalMetric S} {r : Depth S} {p : T → S}

theorem Span.le {f : T → X} (hf : r.Span g p f)
    {x y K} (h : r.ControlledPathLift g p x y K) : dist (f x) (f y) ≤ K * g.d (p x) (p y) := by
  obtain ⟨hK,e,R,hx,hy,hR,h⟩ := h
  have h' (z) (hz : g.d (p x) z ≤ R) : g.BondDomination id (f ∘ e) z K := by
    obtain ⟨he,heid,hr⟩ := h z hz
    have : p (e z) = z := heid.self_of_nhds
    exact (((hf (e z)).pre he).congr heid .rfl).mono (by rwa [this])
  simpa only [Function.comp_apply,hx,hy] using ConformalMetric.dist_le_in h' hK hR

theorem eventually_fetch (hp : IsLocalHomeomorph p)
    (x : T) {K} (hK : r.bound g (p x) < K) :
    ∀ᶠ z in 𝓝 (x,x), r.ControlledPathLift g p z.1 z.2 K := by
  let := g.metricSpace
  have hk := (r.bound_pos g (p x)).trans hK
  obtain ⟨w,hw,rfl⟩ := hp x
  obtain ⟨R,hr,hR⟩ := Metric.mem_nhds_iff.mp <|
    inter_mem (w.open_target.mem_nhds (w.map_source hw))
      ((r.continuous_bound g).continuousAt (gt_mem_nhds hK))
  have hf := hp.continuous
  filter_upwards [(hf.comp continuous_fst).continuousAt
      (Metric.ball_mem_nhds (w x) (half_pos hr)),
    continuous_fst.continuousAt.eventually (w.eventually_left_inverse hw),
    continuous_snd.continuousAt.eventually (w.eventually_left_inverse hw),
    ((hf.comp continuous_fst).dist (hf.comp continuous_snd)).continuousAt
      (gt_mem_nhds (show dist (w x) (w x) < R/2 by rw [dist_self]; exact half_pos hr))]
    with a (hx : dist (w a.1) (w x) < R/2) h1 h2 ha
  refine ⟨hk,w.symm,R/2,h1,h2,ha,fun z hz => ?_⟩
  change dist (w a.1) z ≤ R/2 at hz
  rw [dist_comm] at hz
  have hlt : dist z (w x) < R :=
    (dist_triangle _ (w a.1) _).trans_lt ((add_lt_add_of_le_of_lt hz hx).trans_eq (add_halves R))
  obtain ⟨hz',hb⟩ := hR hlt
  exact ⟨w.symm.continuousAt hz',w.eventually_right_inverse hz',le_of_lt hb⟩

theorem span_iff (hp : IsLocalHomeomorph p) {f : T → X} :
    r.Span g p f ↔ ∀ x y K, r.ControlledPathLift g p x y K → dist (f x) (f y) ≤ K * g.d (p x) (p y) :=
  ⟨fun h _ _ _ => h.le, fun h x _ hK =>
    (eventually_fetch hp x hK).mono fun _ => h _ _ _⟩

theorem span_lim (hp : IsLocalHomeomorph p)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    {f : (i : ι) → T → Y i} (hf : ∀ᶠ i in l, r.Span g p (f i))
    {F : T → X} (hF : ∀ x y, Tendsto (fun i => dist (f i x) (f i y)) l (𝓝 (dist (F x) (F y)))) :
    r.Span g p F :=
  (span_iff hp).mpr fun x y _ h => le_of_tendsto (hF x y) (hf.mono fun _ hi => hi.le h)

theorem span_continuousMap (hp : IsLocalHomeomorph p)
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {F : T → C(ι,X)} :
    r.Span g p F ↔ ∀ i, r.Span g p (fun x => F x i) :=
  ⟨fun h i => h.nonexp (F := fun z => z i) (fun _ _ => ContinuousMap.dist_apply_le_dist _),
   fun h => (span_iff hp).mpr fun _ _ _ w =>
    (ContinuousMap.dist_le (mul_nonneg w.1.le (g.d_nonneg ..))).mpr fun i => (h i).le w⟩

end Connected

variable {g : ConformalMetric S} {r : Depth S} {p : T → S}

theorem Span.dist_le [PreconnectedSpace S]
    {f : S → X} (hf : r.Span g id f) (x y : S) :
    dist (f x) (f y) ≤ r.bound g x * (1 + g.d x y) ^ r.m * g.d x y := by
  have t : Continuous (fun R : ℝ => r.bound g x * (1 + max R 0) ^ r.m * g.d x y) :=
    (continuous_const.mul ((continuous_const.add
      (continuous_id.max continuous_const)).rpow_const (fun _ => Or.inr r.m_nonneg))).mul
      continuous_const
  suffices dist (f x) (f y) ≤ r.bound g x * (1 + max (g.d x y) 0)^r.m * g.d x y from
    by rwa [max_eq_left (g.d_nonneg ..)] at this
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (t.continuousWithinAt (s := Ioi (g.d x y))) ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hx := r.bound_pos g x
  refine ConformalMetric.dist_le_in (fun z hz => (hf z).mono ?_) (by positivity) hR
  have hz0 := g.d_nonneg x z
  exact (r.slide g x z).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (by gcongr; exact le_max_of_le_left hz) r.m_nonneg) hx.le)

theorem Span.growth [PreconnectedSpace S]
    {f : S → ℝ} (hf : r.Span g id f) :
    ∃ s : Depth S, ∀ x, f x ≤ s.bound g x := by
  have : Nonempty S := ⟨r.base⟩
  obtain ⟨a,ha⟩ := exists_ge g (f r.base)
  obtain ⟨b,hb⟩ := r.exists_mul (⟨r.base,1,one_pos,1,zero_le_one⟩) g
  obtain ⟨s,hs⟩ := a.exists_add b g
  refine ⟨s, fun x => le_trans ?_ (hs x)⟩
  rw [← sub_le_iff_le_add']
  refine (sub_le_sub_left (ha x) _).trans ?_
  refine ((le_abs_self _).trans ?_).trans (hb x)
  rw [← Real.dist_eq,dist_comm]
  refine (hf.dist_le _ _).trans ?_
  rw [bound_base]
  change r.bound g x * g.d r.base x ≤
    r.bound g x * (1 * (1 + g.d r.base x) ^ (1 : ℝ))
  rw [one_mul,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (by linarith) (r.bound_pos g x).le

omit [IsSurface S] in
theorem span_pre (hp : Reg p) {f : S → X} :
    r.Span g p (f ∘ p) ↔ r.Span g id f :=
  ⟨fun h x => by
    obtain ⟨y,rfl⟩ := hp.surj x
    exact (ConformalMetric.tension_pre_iff (hp.cover.isLocalHomeomorph.map_nhds_eq y)).mp (h y),
   fun h x => (h _).pre hp.cover.continuous.continuousAt⟩

theorem Span.growth_deck (hp : Reg p)
    {f : T → ℝ} (hf : r.Span g p f)
    (hinv : ∀ γ : deck p, ∀ x, f (γ.val x) = f x) :
    ∃ s : Depth S, ∀ x, f x ≤ s.bound g (p x) := by
  have h : Function.FactorsThrough f p := by
    intro x y hy
    obtain ⟨γ,rfl⟩ := hp.transitive hy
    exact (hinv γ x).symm
  obtain ⟨φ,rfl⟩ := (Function.factorsThrough_iff ..).mp h
  have := hp.base_connected
  obtain ⟨s,hs⟩ := ((span_pre hp).mp hf).growth
  exact ⟨s, fun x => hs (p x)⟩

end Depth

theorem Admissible.growth {g : ConformalMetric S} {p : T → S}
    (hp : Reg p) {ρ : deck p →* (X ≃ᵢ X)}
    {f h : T → X} (hf : Admissible g ρ f) (hh : Admissible g ρ h) :
    ∃ r : Depth S, ∀ x, dist (f x) (h x) ≤ r.bound g (p x) := by
  have := hp.base_connected
  obtain ⟨r,hr⟩ := hf.span
  obtain ⟨s,hs⟩ := hh.span
  obtain ⟨u,hu⟩ := r.exists_add s g
  apply Depth.Span.growth_deck (r := u) hp
  · exact fun x => ((hr x).to_dist (hs x)).mono (hu _)
  · intro γ x
    rw [hf.eqv, hh.eqv]
    exact (ρ γ).dist_eq ..

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
