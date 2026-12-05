module

public import OAI.Yamabe.Rn.Coordinates
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Urysohn

namespace OAI

/-!
# Segments in convex coordinate charts

Join points by pulling back straight segments in the model space. The resulting
family of paths will be used to compare parallel transport.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped ENNReal

namespace Yamabe.Continuation.PerturbedEquations.Observations

local notation "E" => Rn 4
local notation "J" => Set.Icc (0 : ℝ) 1

/-- A coordinate chart and a ball within it. -/
structure ConvexChart (X : Type) [TopologicalSpace X] where
  target : Set E
  open_target : IsOpen target
  convex_target : Convex ℝ target
  back : E → X
  coord : X → E
  continuous_back : ContinuousOn back target
  continuous_coord : ContinuousOn coord (back '' target)
  coord_back {z} : z ∈ target → coord (back z) = z
  open_back : IsOpen (back '' target)
  a : E
  r : ℝ
  inside : Metric.closedBall a r ⊆ target

variable {X : Type} [TopologicalSpace X]

namespace ConvexChart
variable (T : ConvexChart X)

/-- Chart domain. -/
def image : Set X := T.back '' T.target

/-- Closed testing ball. -/
def closedBallImage : Set X := T.back '' Metric.closedBall T.a T.r

/-- Open testing ball. -/
def openBallImage : Set X := T.back '' Metric.ball T.a T.r

def chartSegment (p : X × X) (t : ℝ) : X :=
  T.back (AffineMap.lineMap (T.coord p.1) (T.coord p.2) t)

variable {x y : X} {z : E} {p : X × X}

theorem openBallImage_closedBallImage : T.openBallImage ⊆ T.closedBallImage :=
  image_mono Metric.ball_subset_closedBall

theorem closedBallImage_image : T.closedBallImage ⊆ T.image :=
  image_mono T.inside

theorem openBallImage_image : T.openBallImage ⊆ T.image :=
    T.openBallImage_closedBallImage.trans T.closedBallImage_image

theorem ball_target : Metric.ball T.a T.r ⊆ T.target :=
  Metric.ball_subset_closedBall.trans T.inside

theorem open_image : IsOpen T.image := T.open_back

theorem compact_closedBallImage : IsCompact T.closedBallImage :=
  (isCompact_closedBall _ _).image_of_continuousOn (T.continuous_back.mono T.inside)

theorem map_coord (hx : x ∈ T.image) : T.coord x ∈ T.target := by
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [T.coord_back hz]

theorem back_coord (hx : x ∈ T.image) : T.back (T.coord x) = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [T.coord_back hz]

theorem openBallImage_coord (hx : x ∈ T.openBallImage) : T.coord x ∈ Metric.ball T.a T.r := by
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [T.coord_back (T.ball_target hz)]

theorem open_openBallImage : IsOpen T.openBallImage := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hr := T.open_image.mem_nhds (T.openBallImage_image hx)
  have hb := (T.continuous_coord.continuousAt hr).preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (T.openBallImage_coord hx))
  exact mem_of_superset (inter_mem hr hb) fun y hy => ⟨_, hy.2, T.back_coord hy.1⟩

theorem line_target (hp : p ∈ T.image ×ˢ T.image) {t} (ht : t ∈ J) :
    AffineMap.lineMap (T.coord p.1) (T.coord p.2) t ∈ T.target :=
  T.convex_target.lineMap_mem (T.map_coord hp.1) (T.map_coord hp.2) ht

theorem start (hp : p ∈ T.image ×ˢ T.image) : T.chartSegment p 0 = p.1 := by
  rw [chartSegment, AffineMap.lineMap_apply_zero, T.back_coord hp.1]

theorem finish (hp : p ∈ T.image ×ˢ T.image) : T.chartSegment p 1 = p.2 := by
  rw [chartSegment, AffineMap.lineMap_apply_one, T.back_coord hp.2]

theorem continuous_edge :
    ContinuousOn (Function.uncurry T.chartSegment) ((T.image ×ˢ T.image) ×ˢ J) := by
  unfold Function.uncurry chartSegment
  refine T.continuous_back.comp' ?_ (fun _ h => T.line_target h.1 h.2)
  refine ContinuousOn.lineMap ?_ ?_ continuousOn_snd
  · exact T.continuous_coord.comp' (continuousOn_fst.fst) (fun _ h => h.1.1)
  · exact T.continuous_coord.comp' (continuousOn_fst.snd) (fun _ h => h.1.2)

/-- Sampling pairs for the convex chart. -/
def pairs : Set (X × X) := T.closedBallImage ×ˢ T.closedBallImage

theorem pairs_image : T.pairs ⊆ T.image ×ˢ T.image :=
  prod_mono T.closedBallImage_image T.closedBallImage_image

theorem compact_pairs : IsCompact T.pairs := T.compact_closedBallImage.prod T.compact_closedBallImage

/-- Pairs whose edge hits q. -/
def pairsThrough (q : X) : Set (X × X) :=
  Prod.fst '' ((T.pairs ×ˢ J) ∩ (Function.uncurry T.chartSegment) ⁻¹' {q})

theorem compact_pairsThrough [T2Space X] (q : X) : IsCompact (T.pairsThrough q) := by
  have hc := T.compact_pairs.prod (show IsCompact J from isCompact_Icc)
  have he := T.continuous_edge.mono (prod_mono T.pairs_image (Subset.refl J))
  exact (hc.of_isClosed_subset
    (he.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
    inter_subset_left).image continuous_fst

/-- The entire coordinate line through z and w, as long as it's in the chart. -/
def segmentImage (z w : E) : Set X :=
  (T.back ∘ (AffineMap.lineMap z w : ℝ →ᵃ[ℝ] E)) ''
    ((AffineMap.lineMap z w : ℝ →ᵃ[ℝ] E) ⁻¹' T.target)

theorem mem_segmentImage {q : X} (hp : p ∈ T.pairsThrough q) (hn : p.1 ≠ q) :
    p.2 ∈ T.segmentImage (T.coord p.1) (T.coord q) := by
  obtain ⟨⟨p, t⟩, ⟨⟨hp, ht⟩, he⟩, rfl⟩ := hp
  replace hp := T.pairs_image hp
  change T.chartSegment p t = q at he
  subst q
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hn (T.start hp).symm
  have hc := T.coord_back (T.line_target hp ht)
  unfold chartSegment at *
  dsimp only at *
  rw [hc]
  refine ⟨t⁻¹, ?_, ?_⟩
  · rw [mem_preimage, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ ht0, AffineMap.lineMap_apply_one]
    exact T.map_coord hp.2
  · rw [Function.comp_apply, AffineMap.lineMap_lineMap_right,
      inv_mul_cancel₀ ht0, AffineMap.lineMap_apply_one, T.back_coord hp.2]

variable [T2Space X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem ae_not_pairsThrough (ht : ∀ z w, μ (T.segmentImage z w) = 0)
    {q : X} (hq : ∀ᵐ x ∂μ, x ≠ q) :
    ∀ᵐ p ∂μ.prod μ, p ∉ T.pairsThrough q := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun p => p ∉ T.pairsThrough q)
    ((T.compact_pairsThrough q).measurableSet.compl)).mpr
  refine hq.mono fun x hx => ?_
  apply ae_iff.mpr
  refine measure_mono_null ?_ (ht (T.coord x) (T.coord q))
  exact fun y h => T.mem_segmentImage (p := (x, y)) (not_not.mp h) hx

end ConvexChart

/-- The tests at this pair depend only on what happens on K. -/
def Within (s : Set (ConvexChart X)) (K : Set X) (p : X × X) : Prop :=
  p.1 ∈ K ∧ ∀ T ∈ s, p ∈ T.pairs → MapsTo (T.chartSegment p) J K

variable [T2Space X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem large_compact {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) {ε : ℝ} (he : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ μ.real Kᶜ ≤ ε ∧ ∀ x ∈ K, p x := by
  obtain ⟨U, hu, ho, hle⟩ := Set.exists_isOpen_lt_of_lt _ _
    ((ae_iff.mp h).trans_lt (ENNReal.ofReal_pos.mpr he))
  refine ⟨Uᶜ, ho.isClosed_compl.isCompact, ?_, ?_⟩
  · rw [compl_compl]
    exact (ENNReal.toReal_lt_of_lt_ofReal hle).le
  · exact fun x hx => Classical.byContradiction fun hn => hx (hu hn)

/-- Constrain all segments to a compactum in X minus finite D at small cost. -/
theorem large_pairs {s : Set (ConvexChart X)} (hs : s.Finite)
    (ht : ∀ T ∈ s, ∀ z w, μ (T.segmentImage z w) = 0)
    (ha : ∀ q, ∀ᵐ x ∂μ, x ≠ q)
    {D : Set X} (hD : D.Finite) {ε : ℝ} (he : 0 < ε) :
    ∃ K, IsCompact K ∧ K ⊆ Dᶜ ∧
      ∃ P : Set (X × X), IsCompact P ∧ (μ.prod μ).real Pᶜ ≤ ε ∧
        ∀ p ∈ P, Within s K p := by
  have hae : ∀ᵐ p ∂μ.prod μ, ∀ q ∈ D, p.1 ≠ q ∧ ∀ T ∈ s, p ∉ T.pairsThrough q := by
    refine (ae_ball_iff hD.countable).mpr fun q _ => ?_
    refine (Measure.quasiMeasurePreserving_fst.ae (ha q)).and ?_
    exact (ae_ball_iff hs.countable).mpr fun T hT => T.ae_not_pairsThrough (ht T hT) (ha q)
  obtain ⟨P, hP, hε, havoid⟩ := large_compact hae he
  let paths (T : ConvexChart X) :=
    Function.uncurry T.chartSegment '' ((P ∩ T.pairs) ×ˢ J)
  refine ⟨(Prod.fst '' P) ∪ ⋃ T ∈ s, paths T, ?_, ?_, P, hP, hε, ?_⟩
  · refine (hP.image continuous_fst).union (hs.isCompact_biUnion fun T _ => ?_)
    refine ((hP.inter_right T.compact_pairs.isClosed).prod isCompact_Icc).image_of_continuousOn ?_
    exact T.continuous_edge.mono (prod_mono (inter_subset_right.trans T.pairs_image) (Subset.refl J))
  · refine union_subset ?_ (iUnion₂_subset fun T hT => ?_)
    · rintro _ ⟨p, hp, rfl⟩ hm
      exact (havoid p hp _ hm).1 rfl
    · rintro _ ⟨⟨p, t⟩, ⟨⟨hp, hpair⟩, ht⟩, rfl⟩ hm
      exact (havoid p hp _ hm).2 T hT ⟨(p, t), ⟨⟨hpair, ht⟩, rfl⟩, rfl⟩
  · intro p hp
    refine ⟨Or.inl (mem_image_of_mem _ hp), fun T hT hpair t ht => Or.inr ?_⟩
    exact mem_iUnion₂.mpr ⟨T, hT, (p, t), ⟨⟨hp, hpair⟩, ht⟩, rfl⟩

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
