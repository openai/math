module

import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.IsometryFamily
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PoissonExtension
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CircleInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.BoundaryCommutation

/-!
# Disk interpolation for finite measurable boundary data

Approximate in mean by chords, giving an interior limit. Poisson domination
gives radial limits, hence general comparisons and uniqueness.
-/

public section

noncomputable section

open Metric Filter Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

local notation "𝔻" => ball (0:ℂ) 1
local notation "𝔻'" => closedBall (0:ℂ) 1
local notation "m" => OAI.Analysis.Harmonic.circleMeasure
local notation "R" => Ioo (0:ℝ) 1
local notation "topEdge" => 𝓝[<] (1:ℝ)

open OAI.NumberTheory.Transcendence.Schanuel.CAT

theorem measurableDiskLaws_holds : MeasurableDiskLaws where
  fatou := fatou_pi
  mean := Trace.mean
  poisson h hu := ⟨h.integrable hu.1, h.poisson hu⟩

variable {X : Type*} [MetricSpace X] {u v : ℂ → X} {b b' : Circle → X}

theorem Simple.int_const (hb : Simple b) (x : X) :
    Integrable (fun ζ => dist (b ζ) x) m := by
  simpa only [ContinuousMap.const_apply, dist_comm x] using hb.int_loop (ContinuousMap.const _ x)

theorem Simple.leb (hb : Simple b) : ∀ᵐ ζ ∂m, LebPoint b ζ := by
  have := hb.finite.fintype
  filter_upwards [ae_all_iff.mpr (fun x : range b => ae_lebPoint (hb.int_const x))] with ζ h
  simpa [LebPoint] using h ⟨_, mem_range_self ζ⟩

lemma Trace.dist (hu : Trace u b) (hv : Trace v b') :
    Trace (fun z => dist (u z) (v z)) (fun ζ => dist (b ζ) (b' ζ)) where
  radial := (hu.radial.and hv.radial).mono fun _ h => Tendsto.dist h.1 h.2
  bounded := by
    obtain ⟨D,hD⟩ := isBounded_iff.mp (hu.bounded.union hv.bounded)
    refine (isCompact_Icc (a := 0) (b := D)).isBounded.subset (image_subset_iff.mpr fun z hz => ?_)
    exact ⟨dist_nonneg, hD (.inl (mem_image_of_mem _ hz)) (.inr (mem_image_of_mem _ hz))⟩

variable [WSpace X]

lemma solves_const (x : X) : Solves (fun _ => x) (fun _ => x) where
  holo := .const ..
  bounded := isCompact_singleton.isBounded.subset (image_subset_iff.mpr (fun _ _ => rfl))
  radial := .of_forall fun _ => tendsto_const_nhds

lemma Solves.less (hu : Solves u b) (hv : Solves v b') {z} (hz : z ∈ 𝔻) :
    dist (u z) (v z) ≤ ∫ ζ, kernel z ζ * dist (b ζ) (b' ζ) ∂m :=
  (hu.toTrace.dist hv.toTrace).poisson (hu.holo.psh_dist hv.holo) _ hz

lemma Solves.zero (hu : Solves u b) (hv : Solves v b') :
    dist (u 0) (v 0) ≤ ∫ ζ, dist (b ζ) (b' ζ) ∂m := by
  simpa using hu.less hv (mem_ball_self zero_lt_one)

lemma Solves.unique (hu : Solves u b) (hv : Solves v b) : EqOn u v 𝔻 :=
  fun _ hz => dist_le_zero.mp (by simpa using hu.less hv hz)

lemma Solves.at_point (hu : Solves u b) {ζ} (hζ : LebPoint b ζ) : Radial u ζ (b ζ) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (climbs.mono fun _ hr => hu.less (solves_const (b ζ)) (rim hr ζ))
    (kernel_vanishes hζ ((hu.toTrace.dist (solves_const (b ζ)).toTrace).integrable
      (hu.holo.psh_dist (solves_const (b ζ)).holo).1)))

lemma Solves.dist_int (hu : Solves u b) (hv : Solves v b') :
    Integrable (fun ζ => dist (b ζ) (b' ζ)) m :=
  (hu.toTrace.dist hv.toTrace).integrable (hu.holo.psh_dist hv.holo).1

variable [DiskSpace X]

lemma solves_fill (c : C(Circle,X)) : Solves (fill c) c where
  holo := (wholo_fill _).mono ball_subset_closedBall
  bounded := ((isCompact_closedBall ..).image_of_continuousOn (continuousOn_fill c)).isBounded.subset
    (image_mono ball_subset_closedBall)
  radial := by
    apply Eventually.of_forall
    intro ζ
    rw [← fill_circle]
    exact ((continuousOn_fill c _ (sphere_subset_closedBall ζ.prop)).mono
      ball_subset_closedBall).tendsto.comp (approaches ζ)

/-- Distance comparison to a loop solution with the target data on the RHS. -/
private def Beats (u : ℂ → X) (b : Circle → X) (z : ℂ) : Prop :=
  ∀ d : C(Circle,X), dist (fill d z) (u z) ≤ ∫ ζ, kernel z ζ * dist (d ζ) (b ζ) ∂m

omit [WSpace X] [DiskSpace X] in
private lemma kernel_err {z} (hz : z ∈ 𝔻) {C} (h : ∀ ζ, kernel z ζ ≤ C)
    {d : Circle → X} (hi : Integrable (fun ζ => dist (d ζ) (b ζ)) m) :
    (∫ ζ, kernel z ζ * dist (d ζ) (b ζ) ∂m) ≤ C * ∫ ζ, dist (d ζ) (b ζ) ∂m := by
  rw [← integral_const_mul]
  exact integral_mono (kernel_int hz hi) (hi.const_mul _)
    (fun ζ => mul_le_mul_of_nonneg_right (h ζ) dist_nonneg)

variable {c : ℕ → C(Circle,X)}

omit [DiskSpace X] in
private lemma uniform_of_beats (hb : Simple b) (hu : ∀ z ∈ 𝔻, Beats u b z)
    (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0))
    {K} (hK : IsCompact K) (h : K ⊆ 𝔻) :
    TendstoUniformlyOn (fun n => fill (c n)) u atTop K := by
  obtain ⟨C,-,hC⟩ := kernel_bound hK h
  have t := hc.const_mul C
  rw [mul_zero] at t
  exact Metric.tendstoUniformlyOn_iff.2 (fun _ he => (t.eventually (gt_mem_nhds he)).mono
    fun n hn z hz => (dist_comm ..).trans_lt
      (((hu z (h hz) _).trans (kernel_err (h hz) (hC z hz) (hb.int_loop _))).trans_lt hn))

variable [CompleteSpace X]

private lemma limit_beats (hb : Simple b)
    (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0)) :
    ∃ u, ∀ z ∈ 𝔻, Beats u b z := by
  let F (z : ℂ) n := fill (c n) z
  let : Nonempty X := ⟨b 1⟩
  refine ⟨fun z => limUnder atTop (F z), fun z hz => ?_⟩
  let cost (d : C(Circle,X)) := ∫ ζ, kernel z ζ * dist (d ζ) (b ζ) ∂m
  have pair (d) (n) : dist (fill d z) (F z n) ≤ cost d + cost (c n) := by
    refine ((solves_fill d).less (solves_fill _) hz).trans ?_
    unfold cost
    rw [← integral_add (kernel_int hz (hb.int_loop _)) (kernel_int hz (hb.int_loop _))]
    refine integral_mono (kernel_int hz (ci (d.continuous.dist (c n).continuous)))
      ((kernel_int hz (hb.int_loop _)).add (kernel_int hz (hb.int_loop _))) (fun ζ => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle_right ..) (kernel_nonneg hz ζ)
  have t : Tendsto (fun n => cost (c n)) atTop (𝓝 0) := by
    obtain ⟨C,-,hC⟩ := kernel_bound isCompact_singleton (singleton_subset_iff.mpr hz)
    exact squeeze_zero (fun _ => integral_nonneg fun _ =>
      mul_nonneg (kernel_nonneg hz _) dist_nonneg)
      (fun n => kernel_err hz (hC z rfl) (hb.int_loop (c n))) (by simpa using hc.const_mul C)
  have cq : CauchySeq (F z) := by
    refine Metric.cauchySeq_iff.2 (fun ε he => ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (half_pos he)))
    exact ⟨N, fun j hj i hi => (pair (c j) i).trans_lt
      ((add_lt_add (hN j hj) (hN i hi)).trans_eq (add_halves _))⟩
  intro d
  have tend := (t.const_add (cost d))
  rw [add_zero] at tend
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist cq.tendsto_limUnder) tend (pair d)

omit [CompleteSpace X] in
private lemma solves_of_beats (hb : Simple b) (hu : ∀ z ∈ 𝔻, Beats u b z)
    (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0)) :
    Solves u b := by
  have bound z (hz : z ∈ 𝔻) x :
      dist (u z) x ≤ ∫ ζ, kernel z ζ * dist (b ζ) x ∂m := by
    have h := hu z hz (ContinuousMap.const Circle x)
    have eq := (solves_fill (ContinuousMap.const Circle x)).unique (solves_const x) hz
    rw [eq, dist_comm] at h
    simpa only [ContinuousMap.const_apply, dist_comm x] using h
  refine ⟨⟨?_,hb.leb.mono fun ζ hζ => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (climbs.mono fun _ hr => bound _ (rim hr ζ) _)
      (kernel_vanishes hζ (hb.int_const _)))⟩, ?_⟩
  · obtain ⟨D,hD⟩ := isBounded_iff.mp hb.finite.isCompact.isBounded
    refine (isBounded_closedBall (x := b 1) (r := D)).subset (image_subset_iff.mpr fun z hz => ?_)
    exact mem_closedBall.mpr ((bound z hz (b 1)).trans
      ((integral_mono (kernel_int hz (hb.int_const _)) (kernel_int hz (integrable_const D))
        fun ζ => mul_le_mul_of_nonneg_left
          (hD (mem_range_self ζ) (mem_range_self 1)) (kernel_nonneg hz ζ)).trans_eq
            (by rw [integral_mul_const, kernel_one hz, one_mul])))
  · have loc : ∀ z ∈ 𝔻, ∃ t ∈ 𝓝 z, WHolo u t := by
      intro z hz
      obtain ⟨K,hK,hzK,h⟩ := exists_compact_subset isOpen_ball hz
      exact ⟨K, mem_interior_iff_mem_nhds.mp hzK, WHolo.uniform_lim
        (uniform_of_beats hb hu hc hK h) (.of_forall fun _ => (solves_fill _).holo.mono h)⟩
    refine WHolo.of_locally (fun z hz => ?_) (fun z hz => loc z (interior_subset hz))
    obtain ⟨t,nt,ht⟩ := loc z hz
    exact (ht.1.continuousAt nt).continuousWithinAt

variable [Space X]

omit [WSpace X] [DiskSpace X] [CompleteSpace X] in
lemma Simple.approx (hb : Simple b) :
    ∃ c : ℕ → C(Circle, X),
      Bornology.IsBounded (chords (range b)) ∧
      (∀ n ζ, c n ζ ∈ chords (range b)) ∧
      Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0) := by
  obtain ⟨c,_,h,-,t⟩ := hb.signal
  exact ⟨c,(chords_compact hb.finite.isCompact).isBounded,fun n => (h n).2.2.2,t⟩

lemma Simple.solves (hb : Simple b) : Solves (disk b) b := by
  have h : ∃ u, Solves u b := by
    obtain ⟨c,-,-,hc⟩ := hb.approx
    obtain ⟨u,hu⟩ := limit_beats hb hc
    exact ⟨u,solves_of_beats hb hu hc⟩
  rw [disk, dite_eq_left h]
  exact h.choose_spec

lemma Simple.converges (hb : Simple b)
    (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0))
    {K} (hK : IsCompact K) (h : K ⊆ 𝔻) :
    TendstoUniformlyOn (fun n => fill (c n)) (disk b) atTop K :=
  uniform_of_beats hb (fun _ hz d => (solves_fill d).less hb.solves hz) hc hK h

lemma Simple.converges_at (hb : Simple b)
    (hc : Tendsto (fun n => ∫ ζ, dist (c n ζ) (b ζ) ∂m) atTop (𝓝 0))
    {z} (hz : z ∈ 𝔻) :
    Tendsto (fun n => fill (c n) z) atTop (𝓝 (disk b z)) :=
  (hb.converges hc isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at (mem_singleton z)

lemma Simple.mem (hb : Simple b) {s} (hs : IsClosed s) (hw : WClosed s)
    (hs' : chords (range b) ⊆ s) :
    MapsTo (disk b) 𝔻 s := by
  obtain ⟨c,-,cm,hc⟩ := hb.approx
  intro z hz
  refine hs.mem_of_tendsto (hb.converges_at hc hz) (.of_forall fun n => ?_)
  rw [fill_eq hz]
  exact hw _ (fun _ => hs' (cm ..))

section Price

/-- Transfer a comparison with continuous boundary to a simple one.
Continuity of the gauge in its parameter needed only at boundary values. -/
lemma Simple.gauge
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (hb : Simple b) {f : ℂ → P} {a}
    (hf : Trace f a) (hd : DifferentiableOn ℂ f 𝔻)
    (g : X → P → ℝ) (npos : ∀ x y, 0 ≤ g x y)
    {L : ℝ} (lip : ∀ x x' y, |g x y - g x' y| ≤ L * dist x x')
    (cont : ∀ x ∈ range b, Continuous (g x))
    (price : ∀ (c : C(Circle,X)), (∀ ζ, c ζ ∈ chords (range b)) →
      ∀ (q : ℂ → P), AnalyticOnNhd ℂ q (closedBall 0 1) →
        g (fill c 0) (q 0) ≤ ∫ ζ, g (c ζ) (q ζ) ∂m) :
    Integrable (fun ζ => g (b ζ) (a ζ)) m ∧ g (center b) (f 0) ≤ ∫ ζ, g (b ζ) (a ζ) ∂m := by
  have := hb.finite.fintype
  have : ProperSpace P := FiniteDimensional.proper ℂ P
  have cg : Continuous (fun p : range b × P => g p.1.1 p.2) :=
    ((continuous_of_discreteTopology
      (f := fun x : range b => (⟨_, cont x x.2⟩ : C(P,ℝ)))).comp continuous_fst).eval continuous_snd
  have mb : AEStronglyMeasurable (rangeFactorization b) m := by
    borelize X
    exact hb.meas.aemeasurable.subtype_mk.aestronglyMeasurable
  have meas {A : Circle → P} (h : AEStronglyMeasurable A m) :
      AEStronglyMeasurable (fun ζ => g (b ζ) (A ζ)) m :=
    cg.comp_aestronglyMeasurable (mb.prodMk h)
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hf.bounded.isCompact_closure).exists_bound_of_continuousOn
      cg.continuousOn
  refine ⟨Integrable.of_bound (meas (radial_meas hd.continuousOn hf.radial)) C
    (hf.radial.mono fun ζ h => hC (rangeFactorization b ζ, a ζ) ⟨trivial,
      h.mem isClosed_closure (fun _ hz => subset_closure (mem_image_of_mem _ hz))⟩), ?_⟩

  let G (r : ℝ) (ζ : Circle) := g (b ζ) (f (r * (ζ:ℂ)))
  have mg {r} (hr : r ∈ R) : AEStronglyMeasurable (G r) m :=
    meas (on_ring hd.continuousOn hr).aestronglyMeasurable
  have bd {r} (hr : r ∈ R) : ∀ᵐ ζ ∂m, ‖G r ζ‖ ≤ C :=
    .of_forall fun ζ => hC (rangeFactorization b ζ, _) ⟨trivial,
      subset_closure (mem_image_of_mem _ (rim hr ζ))⟩

  refine ge_of_tendsto (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (climbs.mono fun _ hr => mg hr) (climbs.mono fun _ hr => bd hr)
    (integrable_const _) (hf.radial.mono fun ζ h =>
      (cont _ (mem_range_self ζ)).continuousAt.tendsto.comp h)) ?_
  filter_upwards [climbs] with r hr
  have gi := Integrable.of_bound (mg hr) C (bd hr)
  obtain ⟨c,-,cm,hc⟩ := hb.approx
  have tl : Tendsto (fun n => g (fill (c n) 0) (f 0)) atTop (𝓝 (g (center b) (f 0))) := by
    have t := (tendsto_iff_dist_tendsto_zero.mp
      (hb.converges_at hc (mem_ball_self zero_lt_one))).const_mul L
    rw [mul_zero] at t
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
      (fun _ => dist_nonneg) (fun _ => lip _ _ _) t)
  have tr := (hc.const_mul L).add_const (∫ ζ, G r ζ ∂m)
  rw [mul_zero, zero_add] at tr
  refine le_of_tendsto_of_tendsto' tl tr (fun n => ?_)
  have pp := price (c n) (cm n) _ ((hd.analyticOnNhd isOpen_ball).comp
    (fun _ _ => by fun_prop) (rings hr))
  simp only [Function.comp_apply, mul_zero] at pp
  refine pp.trans ?_
  rw [← integral_const_mul, ← integral_add ((hb.int_loop _).const_mul L) gi]
  exact integral_mono_of_nonneg (.of_forall fun _ => npos _ _)
    (((hb.int_loop _).const_mul L).add gi)
    (.of_forall fun _ => sub_le_iff_le_add.mp (abs_le.mp (lip _ _ _)).2)

end Price

/-! ## W maps preserve disks -/

theorem circleMap_holds.{u,v} : CircleMap.{u,v} where
  map := by
    intro X Y _ _ _ _ _ _ _ _ _ _ f hf b hb z hz
    obtain ⟨c,K,h,t,t'⟩ := hb.signal
    let d (n) : C(Circle,Y) := (⟨_,hf.1⟩ : C(X,Y)).comp (c n)
    have bd := hb.post f
    have dt := bd.mean_level (c := d) (fun n => (h n).1)
      (fun n _ hz => congrArg f ((h n).2.1 hz)) t
      ((chords_compact hb.finite.isCompact).image hf.1).isBounded
      (fun n ζ => mem_image_of_mem f ((h n).2.2.2 ζ))
    refine tendsto_nhds_unique
      ((hf.1.continuousAt.tendsto.comp (hb.converges_at t' hz)).congr (fun n => ?_))
      (bd.converges_at dt hz)
    exact hf.fill_map _ _ (fun _ => rfl) (ball_subset_closedBall hz)

theorem centerMap_holds.{u,v} : CenterMap.{u,v} where
  map := by
    let := circleMap_holds.{u,v}
    intro X Y _ _ _ _ _ _ _ _ _ _ f hf b hb
    exact CircleMap.map hf hb (mem_ball_self zero_lt_one)

/-! ## Fixed partitions and ultralimits -/

omit [WSpace X] [Space X] [DiskSpace X] [CompleteSpace X] in
lemma Partition.simple {D : Type*} {q : Circle → D} (h : Partition q) (a : D → X) :
    Simple (fun ζ => a (q ζ)) :=
  simple_post h.finite h.meas a

lemma Simple.bound (hb : Simple b) (c : C(Circle,X)) :
    dist (wCenter c) (center b) ≤ ∫ ζ, dist (c ζ) (b ζ) ∂m := by
  rw [← fill_zero]
  exact (solves_fill _).zero hb.solves

private lemma Simple.filled (hb : Simple b) (c : C(Circle,X)) {z} (hz : z ∈ 𝔻)
    {A} (h : ∀ ζ, kernel z ζ ≤ A) :
    dist (fill c z) (disk b z) ≤ A * ∫ ζ, dist (c ζ) (b ζ) ∂m :=
  ((solves_fill _).less hb.solves hz).trans (kernel_err hz h (hb.int_loop _))

theorem circleLim_holds.{u,v,w} : CircleLim.{u,v,w} where
  lim := by
    intro ι Y _ _ _ _ _ o U _ D q h b a hl z x hz hx ht
    let B := disk (fun ζ => a (q ζ)) x
    apply B.lim_rep.congr_dist
    refine tendsto_order.2 ⟨fun _ hd => .of_forall fun _ => hd.trans_le dist_nonneg, ?_⟩
    intro ε he
    obtain ⟨K,mx,hsub,hK⟩ := local_compact_nhds (isOpen_ball.mem_nhds hx)
    obtain ⟨C,cn,l⟩ := kernel_bound hK hsub
    let A := C+1
    have k y (hy : y ∈ K) (ζ) : kernel y ζ ≤ A := (l y hy ζ).trans (le_add_of_nonneg_right zero_le_one)
    have pos : 0 < A := by unfold A; positivity
    have hp : 0 < ε/3/A := by positivity
    obtain ⟨v,-,-,vt⟩ := (h.simple a).approx
    obtain ⟨n,en⟩ := (vt.eventually (gt_mem_nhds hp)).exists
    obtain ⟨w,wl⟩ := UL.exists_limC (v n)
    have := h.finite.fintype
    have low : dist B (fill (v n) x) < ε/3 :=
      (dist_comm ..).trans_lt (((h.simple a).filled _ hx (k x (mem_of_mem_nhds mx))).trans_lt
        ((lt_div_iff₀' pos).mp en))
    have visit : UL.Lim (fun i => fill (w i) (z i)) (fill (v n) x) :=
      wl.fill (tendsto_subtype_rng.mpr ht :
        Tendsto (fun i => (⟨z i,ball_subset_closedBall (hz i)⟩ : 𝔻')) U
          (𝓝 ⟨x,ball_subset_closedBall hx⟩))
    filter_upwards [ht.eventually mx, (B.lim_rep.dist visit).eventually (gt_mem_nhds low),
      eventually_all.mpr fun d : range q => Metric.tendstoUniformly_iff.mp
        (wl.tendstoUniformly_dist (hl d).limC_const (v n).continuous continuous_const) _ hp]
      with i mi hlow hi
    have hcost : (∫ ζ, dist (w i ζ) (b i (q ζ)) ∂m) ≤
        (∫ ζ, dist (v n ζ) (a (q ζ)) ∂m) + ε/3/A := by
      have g := (h.simple a).int_loop (v n)
      refine (integral_mono ((h.simple (b i)).int_loop _)
        (g.add (integrable_const (ε/3/A))) (fun ζ => ?_)).trans_eq ?_
      · have hi' := hi ⟨_, mem_range_self ζ⟩ ζ
        rw [dist_comm, Real.dist_eq] at hi'
        exact le_add_of_sub_left_le (abs_lt.mp hi').2.le
      · rw [integral_add' g (integrable_const _)]
        simp
    refine (dist_triangle _ (fill (w i) (z i)) _).trans_lt
      ((add_lt_add hlow (show _ < ε/3+ε/3 from
        ((h.simple (b i)).filled (w i) (hz i) (k _ mi)).trans_lt ((lt_div_iff₀' pos).mp ?_))).trans_eq (by ring))
    rw [add_div]
    exact hcost.trans_lt (add_lt_add_left en _)

theorem centerLim_holds.{u,v,w} : CenterLim.{u,v,w} where
  lim := by
    let := circleLim_holds.{u,v,w}
    intro ι Y _ _ _ _ _ o U _ D q hc b a h
    exact CircleLim.lim hc h (fun _ => mem_ball_self zero_lt_one)
      (mem_ball_self zero_lt_one) tendsto_const_nhds

/-! ## Varying isometries -/

omit [WSpace X] [Space X] [DiskSpace X] [CompleteSpace X] in
lemma Radial.transport {P : Type*} [MetricSpace P] {f : ℂ → P} {a K ζ}
    (g : P → X ≃ᵢ X)
    (hf : Radial f ζ a) (hm : MapsTo f 𝔻 K)
    {x} (hu : Radial u ζ x)
    (hc : ContinuousWithinAt (fun p => g p x) K a) :
    Radial (fun z => g (f z) (u z)) ζ (g a x) := by
  have t : Tendsto (fun r : ℝ => f (r * (ζ:ℂ))) topEdge (𝓝[K] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf, climbs.mono fun _ hr => hm (rim hr ζ)⟩
  refine (hc.tendsto.comp t).congr_dist ?_
  exact (tendsto_iff_dist_tendsto_zero.mp hu).congr
    fun _ => (dist_comm ..).trans ((g _).isometry.dist_eq ..).symm

theorem edge_holds.{u} : Edge.{u} where
  solvers := {
    aeLeb := Simple.leb
    approx := Simple.approx
    solves := Simple.solves
    converges := fun hb _ hc => hb.converges hc
    radial := fun hb => hb.solves.at_point
    mem := Simple.mem
    unique := Solves.unique
    poisson := Solves.less
    distance := Solves.zero
    gauge := Simple.gauge
    vary := by
      intro P _ f a K hf hK hm p b hp g hs hc hv
      refine ⟨⟨?_, ?_⟩, hv⟩
      · exact GateCosts.range_bounded (fun x => g x) (fun x => (g x).isometry)
          hK hs hm hp.bounded
      · filter_upwards [hf.radial, hp.radial, hc] with ζ hr hr' hc'
        exact Radial.transport g hr hm hr' hc'
  }

theorem boundaryData_holds.{u'} (ha : MeasurableDiskLaws) (h : Edge.{u'}) : BoundaryData.{u'} :=
  ⟨ha, h⟩

theorem boundaryInterpolationLaws_holds.{u} (h : BoundaryData.{u}) : BoundaryInterpolationLaws.{u} where
  main := h
  simple := simple_iff
  approx _ := Simple.signal
  split b c K kc agree x := by
    have : K ∩ b ⁻¹' {x} = K ∩ c ⁻¹' {x} :=
      Set.ext fun ζ => and_congr_right fun hζ =>
        show b ζ = x ↔ c ζ = x from by rw [← agree hζ]
    rw [this]
    exact kc.inter_right (isClosed_singleton.preimage c.continuous)
  int_loop := Simple.int_loop
  kernel_int := kernel_int
  int_dist := Solves.dist_int
  comparison hp hq _ hz _ hb :=
    (hp.less hq hz).trans (kernel_err hz hb (hp.dist_int hq))
  kernel_bound := kernel_bound
  solves_fill := solves_fill
  poisson_constant hb x _ hz := hb.solves.less (solves_const x) hz
  lap hb _ hζ := kernel_vanishes hζ (hb.int_const _)
  horizon := horizon

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
