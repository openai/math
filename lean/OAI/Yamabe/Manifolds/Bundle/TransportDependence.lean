module

public import OAI.Yamabe.Manifolds.Bundle.TransportLaws
import OAI.Yamabe.Manifolds.SpaceCurry
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Manifolds.Continue.PathPropagation
import Mathlib.Tactic.Group

namespace OAI

/-!
# Smooth dependence of parallel transport

We want C^n dependence of transport in C^n families of connections
and C^(n+1) families of paths. This is a statement about a bundle map
between the endpoint bundles. By a connectivity argument it suffices
to show it for all short segments. In a local gauge we write transport
in terms of `Velocity.Solver.endpoint`, smooth in the Banach space of
continuous paths. The argument works even for extendible smoothness
on arbitrary parameter spaces.
-/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Function Velocity

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [RegularModel X 1] {P : Bundle X G} {s : Set X}

variable {T : Type*} [TopologicalSpace T] [Space T]
variable {S : Set T} {n : ℕ∞} {A : T → Connection X G} {γ : T → ℝ → X}
  {p : T} {I : Set ℝ}

private theorem param_unit_smooth :
    Smooth n (fun t : Param unitInterval => (t.val : ℝ)) := by
  intro t
  constructor
  refine .of_forall fun z => ⟨(continuous_subtype_val.comp Param.continuous_val).continuousWithinAt,
    ⟨fun _ => (0 : ℝ), .of_forall (fun _ => continuousAt_const), .of_forall fun _ => rfl⟩,
    fun k _ => ⟨fun (t : unitInterval) _ => (t : ℝ), ?_, .of_forall fun _ => rfl⟩⟩
  exact Parametric.param (.of_forall fun _ => continuous_subtype_val.continuousAt)

private theorem smoothWithin_stretch
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hI : Convex ℝ I) (hp : p ∈ S) {a : ℝ} (ha : a ∈ I)
    {v : T → ℝ → V} (hv : SmoothWithin n (uncurry v) (S ×ˢ I) (p,a)) :
    SmoothWithin n (fun z : T × ℝ => stretch (v z.1) a z.2) (S ×ˢ I) (p,a) := by
  unfold stretch
  refine SmoothWithin.curry_toContinuousMap ⟨hp,ha⟩ ?_
  intro k
  let j (z : (T × ℝ) × Param unitInterval) :=
    (z.1.1, AffineMap.lineMap a z.1.2 (z.2.val : ℝ))
  have hj : Smooth n j := by
    simp only [j, AffineMap.lineMap_apply_ring']
    exact smooth_fst.fst.prodMk (((param_unit_smooth.comp smooth_snd).mul
      (smooth_fst.snd.sub smooth_const)).add smooth_const)

  have jm : MapsTo j ((S ×ˢ I) ×ˢ univ) (S ×ˢ I) :=
    fun z hz => ⟨hz.1.1, hI.ordConnected.uIcc_subset ha hz.1.2
      (line_mem _ _ z.2.val.2)⟩
  rw [← show j ((p,a),k) = (p,a) by simp [j]] at hv
  exact (smoothWithin_fst.snd.sub smoothWithin_const).smul (hv.comp hj.smoothWithin jm)

private theorem endpoint_step
    {A : Connection X G} {γ : ℝ → X} (h : P.AdmissiblePath A γ I)
    (hc : Convex ℝ I) (hu : UniqueDiffOnLeaves I) (K : Solver G)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hne : a ≠ b)
    {x : X}
    (hf : ∀ t ∈ uIcc a b, (P.pull γ).SmoothFrameWithin 1 (P.frame x ∘ γ) I t)
    (hv : ContinuousOn (P.radialVelocity A γ I x) (uIcc a b))
    (hm : stretch (P.radialVelocity A γ I x) a b ∈ K.velocities) :
    P.parallelTransportAlong A γ a b =
      P.frame x (γ b) * (K.endpoint (stretch (P.radialVelocity A γ I x) a b))⁻¹ *
      (P.frame x (γ a))⁻¹ := by
  have hab := hc.ordConnected.uIcc_subset ha hb
  obtain ⟨f,hf,hfa,hfb⟩ := h.step K hu hab hf hv hm
  have hg := Parallel.par (h.horizontal hc hu ha)
  have he := parallelW_ratio (convex_uIcc ..) hab hu h.regular hf
    (fun t ht => hg t (hab ht)) left_mem_uIcc right_mem_uIcc
  rw [parallelTransportAlong_self, mul_one, hfa, hfb hne] at he
  exact (eq_inv_mul_iff_mul_eq.mp he).symm

omit [Space T] in
private theorem eventual_seg {a : ℝ} (ha : a ∈ I) (hc : Convex ℝ I)
    {R : T × ℝ → Prop}
    (h : ∀ᶠ z in 𝓝[S ×ˢ I] (p,a), R z) :
    ∀ᶠ b in 𝓝[I] a, ∀ᶠ q in 𝓝[S] p, ∀ t ∈ uIcc a b, R (q,t) := by
  rw [nhdsWithin_prod_eq] at h
  obtain ⟨u,hu,v,hv,hm⟩ := mem_prod_iff.mp h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp hv
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds a hε)] with b hb₁ hb₂
  filter_upwards [hu] with q hq
  intro t ht
  exact hm (a := (q,t)) ⟨hq,hb (((convex_ball a ε).inter hc).ordConnected.uIcc_subset
    ⟨Metric.mem_ball_self hε,ha⟩ ⟨hb₂,hb₁⟩ ht)⟩

namespace TransportFamily

private abbrev RegularPair (P : Bundle X G) (n : ℕ∞)
    (A : T → Connection X G) (γ : T → ℝ → X)
    (S : Set T) (p : T) (a b : ℝ) :=
  (P.pull (fun q => γ q a)).SmoothBundleMapWithin (P.pull (fun q => γ q b)) n
    (fun q => P.parallelTransportAlong (A q) (γ q) a b) S p

omit [RegularModel X 1] in
private theorem pair_self (P : Bundle X G) (n : ℕ∞)
    (A : T → Connection X G) (γ : T → ℝ → X)
    (S : Set T) (p : T) (a : ℝ) : RegularPair P n A γ S p a a := by
  simp only [RegularPair, parallelTransportAlong_self]
  exact smoothBundleMapWithin_one

variable [RegularModel X (n+1)]

private theorem pair_loc (h : P.TransportFamily n A γ s S I)
    (hc : Convex ℝ I) (hu : UniqueDiffOnLeaves I)
    (hp : p ∈ S) {a : ℝ} (ha : a ∈ I) :
    ∀ᶠ b in 𝓝[I] a, RegularPair P n A γ S p a b := by
  obtain ⟨K⟩ := solver_exists G
  let x := γ p a
  let v (q : T) := P.radialVelocity (A q) (γ q) I x
  let w (z : T × ℝ) := stretch (v z.1) a z.2
  have hv : SmoothWithin n (uncurry v) (S ×ˢ I) (p,a) := h.smoothWithin_radialVelocity hu hp ha
  have hw : SmoothWithin n w (S ×ˢ I) (p,a) := smoothWithin_stretch hc hp ha hv

  have hw0 : w (p,a) = 0 := stretch_same _ _
  have hk : SmoothWithin n (K.endpoint ∘ w) (S ×ˢ I) (p,a) := by
    apply SmoothAt.comp_smoothWithin _ hw
    rw [hw0]
    exact K.smoothAt.of_le le_top
  have hm : ∀ᶠ z in 𝓝[S ×ˢ I] (p,a), w z ∈ K.velocities :=
    hw.continuousWithinAt (by rw [hw0]; exact K.mem_nhds_zero)
  have hloc := (((h.eventually_smoothFrameWithin hp ha).and (h.eventually_smoothFrameWithin_ray hp ha)).and
    ((hv.eventually.and hk.eventually).and hm))
  filter_upwards [self_mem_nhdsWithin, eventual_seg ha hc hloc] with b hb hb'
  rcases eq_or_ne a b with rfl | hne
  · exact pair_self ..
  have loc := hb'.self_of_nhdsWithin hp
  have hf (t : ℝ) (ht : t ∈ uIcc a b) :
      (P.pull (fun q => γ q t)).SmoothFrameWithin n (fun q => P.frame x (γ q t)) S p := by
    have ht' := hc.ordConnected.uIcc_subset ha hb ht
    have htγ : SmoothWithin (n+1) (fun q => γ q t) S p :=
      SmoothWithin.comp (f := fun q => (q,t)) (h.smooth_paths (p,t) ⟨hp,ht'⟩)
        (smoothWithin_id.prodMk smoothWithin_const) (fun _ hq => ⟨hq,ht'⟩)
    exact ((loc t ht).1.1.pull (a := fun q => γ q t) htγ
      (fun _ hq => h.maps_slice hq ht')).of_le le_self_add
  have hb_k : SmoothWithin n (fun q => (K.endpoint (w (q,b)))⁻¹) S p :=
    (SmoothWithin.comp (f := fun q => (q,b)) (loc b right_mem_uIcc).2.1.2
      (smoothWithin_id.prodMk smoothWithin_const) (fun _ hq => ⟨hq,hb⟩)).ginv

  have hw' := ((hf b right_mem_uIcc).mul hb_k).mul_inv (hf a left_mem_uIcc)
  have he : (fun q => P.parallelTransportAlong (A q) (γ q) a b)
      =ᶠ[𝓝[S] p]
      fun q => P.frame x (γ q b) * (K.endpoint (w (q,b)))⁻¹ * (P.frame x (γ q a))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, hb'] with q hq hq'
    refine endpoint_step (h.admissiblePath hq) hc hu K ha hb hne
      (fun t ht => (hq' t ht).1.2) ?_ (hq' b right_mem_uIcc).2.2
    intro t ht
    have hvq : SmoothWithin n (v q) (uIcc a b) t :=
      SmoothWithin.comp (f := fun t => (q,t)) (hq' t ht).2.1.1 (smoothWithin_const.prodMk smoothWithin_id)
        (fun _ ht => ⟨hq, hc.ordConnected.uIcc_subset ha hb ht⟩)
    exact hvq.continuousWithinAt
  exact hw'.congr_of_eventuallyEq he (he.self_of_nhdsWithin hp)

theorem smoothBundleMapOn_parallelTransportAlong (h : P.TransportFamily n A γ s S I) (hc : Convex ℝ I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (P.pull (fun q => γ q a)).SmoothBundleMapOn (P.pull (fun q => γ q b)) n
      (fun q => P.parallelTransportAlong (A q) (γ q) a b) S := by
  intro p hp
  rcases eq_or_ne a b with rfl | hne
  · exact pair_self ..
  have hu := uniqueDiffOnLeaves_interval hc ⟨a,ha,b,hb,hne⟩
  refine Continue.pairs hc.isPreconnected (R := RegularPair P n A γ S p)
    ?_ ?_ ha hb
  · intro a ha b hb c hc' hab hbc
    have e := fun q hq => ((h.admissiblePath (p := q) hq).parallelTransportAlong_trans hc ha hb hc').symm
    exact (SmoothBundleMapWithin.mul hbc hab).congr e (e p hp)
  · intro a ha
    filter_upwards [h.pair_loc hc hu hp ha, self_mem_nhdsWithin] with b hab hb
    have e := fun q hq => (h.admissiblePath (p := q) hq).parallelTransportAlong_symm hc ha hb
    exact ⟨hab, (SmoothBundleMapWithin.inv hab).congr e (e p hp)⟩

theorem smoothBundleMapOn_parallelTransport (h : P.TransportFamily n A γ s S (Icc 0 1)) :
    (P.pull (fun q => γ q 0)).SmoothBundleMapOn (P.pull (fun q => γ q 1)) n
      (fun q => P.parallelTransport (A q) (γ q)) S :=
  h.smoothBundleMapOn_parallelTransportAlong (convex_Icc ..) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

theorem smoothBundleMapOn_parallelTransportAlong_var (h : P.TransportFamily n A γ s S I)
    (hc : Convex ℝ I)
    {a b : T → ℝ} (ha : SmoothOn (n+1) a S) (hb : SmoothOn (n+1) b S)
    (ma : MapsTo a S I) (mb : MapsTo b S I) :
    (P.pull (fun q => γ q (a q))).SmoothBundleMapOn (P.pull (fun q => γ q (b q))) n
      (fun q => P.parallelTransportAlong (A q) (γ q) (a q) (b q)) S := by
  let L (p : T) (t : ℝ) := AffineMap.lineMap (a p) (b p) t
  have hl : SmoothOn (n+1) (uncurry L) (S ×ˢ Icc 0 1) := by
    simp only [L, uncurry_def, AffineMap.lineMap_apply_ring']
    have a' := ha.comp (s := S ×ˢ Icc (0 : ℝ) 1) smoothOn_fst (fun _ h => h.1)
    have b' := hb.comp (s := S ×ˢ Icc (0 : ℝ) 1) smoothOn_fst (fun _ h => h.1)
    exact (smoothOn_snd.mul (b'.sub a')).add a'
  have ml : MapsTo (uncurry L) (S ×ˢ Icc 0 1) I :=
    fun _ hp => hc.ordConnected.uIcc_subset (ma hp.1) (mb hp.1) (line_mem _ _ hp.2)
  let δ := fun p => γ p ∘ L p
  have h' : P.TransportFamily n A δ s S (Icc 0 1) :=
    ⟨h.uniqueDiffOnLeaves, h.regular, h.smooth_potentials,
      h.smooth_paths.comp (smoothOn_fst.prodMk hl) (fun _ hp => ⟨hp.1,ml hp⟩),
      fun z hp => h.maps_slice hp.1 (ml hp)⟩

  have h'' := h'.smoothBundleMapOn_parallelTransport
  rw [show (fun q => δ q 0) = (fun q => γ q (a q)) by funext; simp [δ,L],
      show (fun q => δ q 1) = (fun q => γ q (b q)) by funext; simp [δ,L]] at h''
  apply h''.congr
  intro p hp
  have hr : SmoothOn 1 (L p) (Icc 0 1) :=
    (hl.of_le le_add_self).comp (smoothOn_const.prodMk smoothOn_id) (fun _ ht => ⟨hp,ht⟩)
  have mr : MapsTo (L p) (Icc 0 1) I := fun t ht => ml (x := (p,t)) ⟨hp,ht⟩
  simpa only [δ,L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]
    using ((h.admissiblePath hp).parallelTransport_comp hc hr mr).symm

end TransportFamily

variable [RegularModel X (n+1)]

/-- Smooth dependence on paths. -/
theorem SmoothConnectionOn.smoothBundleMapOn_parallelTransport {A : Connection X G}
    (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s)
    (hγ : SmoothOn (n+1) (uncurry γ) (S ×ˢ Icc 0 1))
    (hm : MapsTo (uncurry γ) (S ×ˢ Icc 0 1) s) :
    (P.pull (fun p => γ p 0)).SmoothBundleMapOn (P.pull (fun p => γ p 1)) n
      (fun p => P.parallelTransport A (γ p)) S :=
  (hA.transportFamily_const hs hP hγ hm).smoothBundleMapOn_parallelTransport

theorem SmoothConnectionOn.smoothBundleMapOn_parallelTransportAlong_var {A : Connection X G}
    (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s)
    (hγ : SmoothOn (n+1) (uncurry γ) (S ×ˢ I))
    (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hc : Convex ℝ I)
    {a b : T → ℝ} (ha : SmoothOn (n+1) a S) (hb : SmoothOn (n+1) b S)
    (ma : MapsTo a S I) (mb : MapsTo b S I) :
    (P.pull (fun p => γ p (a p))).SmoothBundleMapOn (P.pull (fun p => γ p (b p))) n
      (fun p => P.parallelTransportAlong A (γ p) (a p) (b p)) S :=
  (hA.transportFamily_const hs hP hγ hm).smoothBundleMapOn_parallelTransportAlong_var hc ha hb ma mb

end Yamabe.Manifolds.Bundle

end

end

end OAI
