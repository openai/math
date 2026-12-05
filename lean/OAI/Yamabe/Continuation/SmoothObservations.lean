module

public import OAI.Yamabe.Continuation.FiniteChartCover
public import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Comparing smooth sections and transports

A section assigns a vector to each point and transport assigns a fiber map to
each pair of points in a chart. A match of distance zero yields a smooth bundle
isomorphism preserving the vectors and the transports.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

open Filter Topology MeasureTheory Set

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

variable
  {G : Type} [Group G] [MetricSpace G] [Space G] [SmoothGroup G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  {H : Type} [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H] [T2Space H]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (X G H V) in
/-- Setup data: ground, representation, projected group to keep fixed. -/
structure TransportData where
  cover : FiniteChartCover X
  rot : G →G H
  rep : G →G (V ≃L[ℝ] V)
  iso (g) : Isometry (rep g)

namespace TransportData

variable (r : TransportData X G H V)

def actionData : IsometricActionData X G V where
  charts := r.cover.charts
  structureGroup := r.rot.toMonoidHom.ker
  closed_structureGroup := isClosed_eq r.rot.smooth.continuous continuous_const
  act g v := r.rep g v
  one v := by rw [map_one]; rfl
  mul g h v := by rw [map_mul]; rfl
  dist_act g := (r.iso g).dist_eq
  continuous_act v := (r.rep.smooth.cle_apply smooth_const).continuous

abbrev pairMeasure := r.cover.μ.prod r.cover.μ

abbrev matchingDistance := r.actionData.rule.matchingDistance r.pairMeasure

/-- Smooth transport data on bundle P. -/
structure SmoothTransport (P : Bundle X G) (a : TransportValues X G V) : Prop where
  vertex : (P.push r.rep).SmoothSection ⊤ a.vertex
  edge (T) (h : T ∈ r.cover.charts) (p) (hp : p ∈ T.image ×ˢ T.image) :
    (P.pull Prod.fst).SmoothBundleMapAt (P.pull Prod.snd) ⊤ (a.transport T) p

section Regular

variable {Z : Type} [TopologicalSpace Z] [Space Z] {n : ℕ∞} {z : Z}

theorem continuous_dist_hom {P Q : Bundle Z G} {f g : Z → G}
    (hf : P.SmoothBundleMapAt Q n f z) (hg : P.SmoothBundleMapAt Q n g z) :
    ContinuousAt (fun y => dist (f y) (g y)) z := by
  have h := (hf.coord Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame).continuousAt.dist
    (hg.coord Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame).continuousAt
  simpa only [dist_mul_right, dist_mul_left] using! h

omit [Model X (Rn 4)] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [SmoothGroup G] [IsIsometricSMul G G]
    [IsIsometricSMul Gᵐᵒᵖ G] [SmoothGroup H] [T2Space H] in
theorem continuous_dist_value {P : Bundle Z G} {f g : Z → V}
    (hf : (P.push r.rep).SmoothSectionAt n f z) (hg : (P.push r.rep).SmoothSectionAt n g z) :
    ContinuousAt (fun y => dist (f y) (g y)) z := by
  refine ContinuousAt.congr_of_eventuallyEq (hf.smoothAt.continuousAt.dist hg.smoothAt.continuousAt)
    (.of_forall fun y => ?_)
  have h := r.iso (P.frame z y)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using!
    h.dist_eq ((r.rep (P.frame z y)).symm (f y)) ((r.rep (P.frame z y)).symm (g y))

private theorem hom_frequently {P Q : Bundle Z H} {f g : Z → H}
    (hf : P.SmoothBundleMapAt Q n f z) (hg : P.SmoothBundleMapAt Q n g z)
    (he : ∃ᶠ y in 𝓝 z, f y = g y) :
    f z = g z := by
  have hc := tendsto_nhds_unique_of_frequently_eq
    (hf.coord Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame).continuousAt (hg.coord Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame).continuousAt
    (he.mono fun y hy => by rw [hy])
  exact mul_left_cancel (mul_right_cancel hc)

private theorem value_frequently {P Q : VectorBundle Z V} {f g : Z → V} {a : Z → V ≃L[ℝ] V}
    (hf : P.SmoothSectionAt n f z) (hg : Q.SmoothSectionAt n g z) (ha : P.SmoothBundleMapAt Q n a z)
    (he : ∃ᶠ y in 𝓝 z, a y (f y) = g y) :
    a z (f z) = g z := by
  have e (y : Z) :
      ((Q.frame z y)⁻¹ * a y * P.frame z y) ((P.frame z y).symm (f y)) =
        (Q.frame z y).symm (a y (f y)) := by
    change (Q.frame z y).symm (a y ((P.frame z y) _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hf' := ((ha.coord Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame).cle_apply hf.smoothAt).continuousAt
  apply (Q.frame z z).symm.injective
  rw [← e z]
  exact tendsto_nhds_unique_of_frequently_eq hf' hg.smoothAt.continuousAt
    (he.mono fun y hy => by rw [e, hy])

end Regular

variable {r} {a b : TransportValues X G V} {P Q : Bundle X G}

/-- Intertwines intertwinement on interiors. -/
structure Intertwines (r : TransportData X G H V) (a b : TransportValues X G V) (g : X → G) :
    Prop where
  rot (x) : r.rot (g x) = 1
  vertex (x) : r.rep (g x) (a.vertex x) = b.vertex x
  edge (T) (h : T ∈ r.cover.charts) (p) (hp : p ∈ T.openBallImage ×ˢ T.openBallImage) :
    g p.2 * a.transport T p = b.transport T p * g p.1

omit [Model X (Rn 4)] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]
    [CompactSpace X] [Boundaryless X] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] in
private theorem exact_of_ae (hr : P.push r.rot = Q.push r.rot)
    (ha : r.SmoothTransport P a) (hb : r.SmoothTransport Q b)
    {g : X → G} (hg : P.SmoothBundleMap Q ⊤ g)
    (hf : ∀ᵐ p ∂r.pairMeasure, r.actionData.IntertwinesWithin a b g 0 p) :
    r.Intertwines a b g := by
  have hf' (p) := frequently_of_ae p (hf.mono fun _ h => IsometricActionData.intertwinesWithin_zero_iff.mp h)
  have hv (x) : ∃ᶠ y in 𝓝 x, r.rot (g y) = 1 ∧ r.rep (g y) (a.vertex y) = b.vertex y := by
    refine (continuous_fst.tendsto (x,x)).frequently ?_
    exact (hf' _).mono fun _ h => ⟨h.1, h.2.1⟩
  constructor
  · intro x
    have h := (hg x).push r.rot
    rw [hr] at h
    exact hom_frequently h Bundle.smoothBundleMapAt_one ((hv x).mono fun _ h => h.1)
  · intro x
    exact value_frequently (ha.vertex x) (hb.vertex x) ((hg x).push r.rep)
      ((hv x).mono fun _ h => h.2)
  · intro T hT p hp
    have hm := prod_mono T.openBallImage_image T.openBallImage_image hp
    have ha' := ((hg.pull smooth_snd) p).mul (ha.edge T hT p hm)
    have hb' := (hb.edge T hT p hm).mul (hg.pull smooth_fst p)
    refine hom_frequently ha' hb' ?_
    refine ((hf' p).and_eventually ((T.open_openBallImage.prod T.open_openBallImage).mem_nhds hp)).mono ?_
    exact fun q h => h.1.2.2 T hT (prod_mono T.openBallImage_closedBallImage T.openBallImage_closedBallImage h.2)

omit [Model X (Rn 4)] [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless
    X] in
/-- Smooth gauge recovery from cost zero. -/
theorem exact_of_zero [CompactSpace G] (hr : P.push r.rot = Q.push r.rot)
    (ha : r.SmoothTransport P a) (hb : r.SmoothTransport Q b) (h : r.matchingDistance a b = 0) :
    ∃ g, P.SmoothBundleMap Q ⊤ g ∧ r.Intertwines a b g := by
  refine Exists.imp (fun g hg => ⟨hg.1, exact_of_ae hr ha hb hg.1 hg.2⟩)
    (IsometricActionData.exists_regular_intertwinesWithin (P.SmoothBundleMapAt Q ⊤) (fun hf he => hf.congr_of_eventuallyEq he.symm)
      continuous_dist_hom r.cover.cover ?_ h)
  · intro T hT x hx k z hz
    have hm : (x,z) ∈ T.image ×ˢ T.image := ⟨T.openBallImage_image hx, T.openBallImage_image hz⟩
    have hs : SmoothAt ⊤ (Prod.mk x) z := smoothAt_const.prodMk smoothAt_id
    have ha' := (ha.edge T hT _ hm).pull (a := Prod.mk x) (y := z) hs
    have hb' := (hb.edge T hT _ hm).pull (a := Prod.mk x) (y := z) hs
    have hk : (P.pull (fun _ => x)).SmoothBundleMapAt (Q.pull (fun _ => x)) ⊤ (fun _ => k) z :=
      smoothAt_const (y := (Q.frame x x)⁻¹ * k * P.frame x x)
    exact (hb'.mul hk).mul ha'.inv

local notation "J" => Set.Icc (0 : ℝ) 1

section Limits

variable (r)

/-- The transport data agree for testing within K. -/
def Agree (K : Set X) (a b : TransportValues X G V) : Prop :=
  ∃ g, ∀ p, Within r.cover.charts K p → r.actionData.IntertwinesWithin a b g 0 p

omit [Model X (Rn 4)] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [SmoothGroup G] [SmoothGroup H] in
theorem agree_refl (K : Set X) (a : TransportValues X G V) : r.Agree K a a :=
  ⟨1, fun p _ => r.actionData.rule.refl a p⟩

variable {L : Type} [TopologicalSpace L] [Space L]

/-- Continuous family of transport data at parameter i, near K. -/
structure ContinuousTransportAt (P : Bundle X G) (K : Set X) (i : L)
    (a : L → TransportValues X G V) : Prop where
  vertex (x) (hx : x ∈ K) :
    ((P.push r.rep).pull Prod.snd).SmoothSectionAt 0 (fun y => (a y.1).vertex y.2) (i, x)
  edge (T) (h : T ∈ r.cover.charts) (p) (hp : p ∈ T.pairs) (hm : MapsTo (T.chartSegment p) J K) :
    (P.pull (fun y => y.2.1)).SmoothBundleMapAt (P.pull (fun y => y.2.2)) 0
      (fun y => (a y.1).transport T y.2) (i, p)

variable {r} {K : Set X} {i : L} {d : L → TransportValues X G V}

omit [Model X (Rn 4)] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [SmoothGroup H] in
theorem ContinuousTransportAt.eventually_intertwinesWithin (h : r.ContinuousTransportAt P K i d)
    {S : Set (X × X)} (hs : IsCompact S) (hw : ∀ p ∈ S, Within r.cover.charts K p)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in 𝓝 i, ∀ p ∈ S, r.actionData.IntertwinesWithin (d j) (d i) 1 e p := by
  refine IsometricActionData.eventually_intertwinesWithin r.cover.finite d hs ?_ ?_ he
  · intro p hp
    have h₁ : SmoothAt 0 (fun y : L × (X × X) => (y.1, y.2.1)) (i, p) :=
      smoothAt_fst.prodMk smoothAt_snd.fst
    have h₂ : SmoothAt 0 (fun y : L × (X × X) => (i, y.2.1)) (i, p) :=
      smoothAt_const.prodMk smoothAt_snd.fst
    have hv := h.vertex _ (hw p hp).1
    have hc := r.continuous_dist_value (P := P.pull (fun y : L × (X × X) => y.2.1))
      (hv.pull (p := fun y : L × (X × X) => (y.1, y.2.1)) (y := (i,p)) h₁)
      (hv.pull (p := fun y : L × (X × X) => (i, y.2.1)) (y := (i,p)) h₂)
    exact hc
  · intro T hT p hp hm
    have hs : SmoothAt 0 (fun y : L × (X × X) => (i, y.2)) (i, p) := smoothAt_const.prodMk smoothAt_snd
    have ht := h.edge T hT p hm ((hw p hp).2 T hT hm)
    have hc := continuous_dist_hom ht
      (ht.pull (a := fun y : L × (X × X) => (i, y.2)) (y := (i,p)) hs)
    exact hc

omit [Model X (Rn 4)] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [SmoothGroup H] in
/-- If a family limits (after matching) away from finite D then costs converge. -/
theorem tendsto_matchingDistance {I : Type} {l : Filter I} {f : I → L} (hf : Tendsto f l (𝓝 i))
    {D : Set X} (hD : D.Finite) {u : I → TransportValues X G V}
    (hh : ∀ K, IsCompact K → K ⊆ Dᶜ →
      ∃ d, r.ContinuousTransportAt P K i d ∧ r.Agree K a (d i) ∧
        ∀ᶠ j in l, r.Agree K (u j) (d (f j)))
    (w : TransportValues X G V) :
    Tendsto (fun j => r.matchingDistance (u j) w) l (𝓝 (r.matchingDistance a w)) := by
  refine MatchingRule.tendsto_matchingDistance (fun e he => ?_) w
  obtain ⟨K, hK, hd, S, hS, hμ, hw⟩ :=
    large_pairs r.cover.finite r.cover.segmentImage_null r.cover.ae_ne hD he
  obtain ⟨d, h, ⟨g, hg⟩, hu⟩ := hh K hK hd
  filter_upwards [hu, hf.eventually (h.eventually_intertwinesWithin hS hw he)] with j hj hf
  obtain ⟨k, hk⟩ := hj
  refine MatchingRule.near_of_subset (g⁻¹ * k) hμ ?_
  intro p hp
  replace hp := not_not.mp hp
  have hm := hw p hp
  simpa only [zero_add, add_zero, one_mul] using!
    ((hk p hm).trans (hf p hp)).trans (hg p hm).symm

omit [Model X (Rn 4)] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [SmoothGroup H] in
theorem continuous_matchingDistance (h : ∀ K i, r.ContinuousTransportAt P K i d)
    (w : TransportValues X G V) :
    Continuous (fun i => r.matchingDistance (d i) w) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_matchingDistance tendsto_id finite_empty (fun K _ _ =>
      ⟨d, h K i, r.agree_refl K _, .of_forall fun _ => r.agree_refl K _⟩) w

end Limits

omit [Model X (Rn 4)] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace
    X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [SmoothGroup G] [SmoothGroup H] in
theorem Agree.matchingDistance_zero (h : r.Agree univ a b) : r.matchingDistance a b = 0 := by
  obtain ⟨g, hg⟩ := h
  exact MatchingRule.matchingDistance_zero_of_intertwinesWithin _ (g := g) fun p =>
    hg p ⟨trivial, fun _ _ _ => mapsTo_univ _ _⟩

end TransportData

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
