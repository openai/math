module

public import OAI.Yamabe.Continuation.Intertwining
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.ChartCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# A finite cover by convex charts

Control the pairs of points whose joining segment passes through a prescribed
point.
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

structure ConvexChart.Smooth (T : ConvexChart X) : Prop where
  coord : SmoothOn ⊤ T.coord T.image
  back : SmoothOn ⊤ T.back T.target

/-- A testing ground: convex charts and measure. -/
structure FiniteChartCover (X : Type) [TopologicalSpace X] [MeasurableSpace X] [Space X] where
  μ : Measure X
  [finite_μ : IsFiniteMeasure μ]
  [positive : μ.IsOpenPosMeasure]
  curve {f : ℝ → X} {s : Set ℝ} (hf : SmoothOn ⊤ f s) : μ (f '' s) = 0
  charts : Set (ConvexChart X)
  finite : charts.Finite
  cover (x) : ∃ T ∈ charts, x ∈ T.openBallImage
  smooth {T} : T ∈ charts → T.Smooth

attribute [instance] FiniteChartCover.finite_μ FiniteChartCover.positive

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [CompactSpace X] in
private theorem exists_convexChart (x : X) :
    ∃ T : ConvexChart X, T.Smooth ∧ x ∈ T.openBallImage := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (Boundaryless.inside x)
  let target := Metric.ball (coord x x) r
  let room := inverseCoord x '' target
  have sub : room ⊆ chartSource x := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mapsTo_inverseCoord x (hb hz)).1
  have ho : IsOpen room := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y hy
    have hsrc := (isOpen_chartSource x).mem_nhds (sub hy)
    have hy' : coord x y ∈ target := by
      obtain ⟨z, hz, rfl⟩ := hy
      rwa [coord_inverseCoord (hb hz)]
    have hc := (continuousAt_coord (sub hy)).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy')
    exact mem_of_superset (inter_mem hsrc hc) fun y hy =>
      ⟨_, hy.2, inverseCoord_coord_plain hy.1⟩
  have hs : SmoothOn ⊤ (coord x) room := (RegularModel.smoothOn_coord x).mono sub
  have hs' : SmoothOn ⊤ (inverseCoord x) target := (smoothOn_inverseCoord x).mono hb
  let T : ConvexChart X := {
    target := target
    open_target := Metric.isOpen_ball
    convex_target := convex_ball _ _
    back := inverseCoord x
    coord := coord x
    continuous_back := hs'.continuousOn
    continuous_coord := hs.continuousOn
    coord_back hz := coord_inverseCoord (hb hz)
    open_back := ho
    a := coord x x
    r := r / 2
    inside := Metric.closedBall_subset_ball (half_lt_self hr)
  }
  exact ⟨T, ⟨hs, hs'⟩, _, Metric.mem_ball_self (half_pos hr), inverseCoord_coord_self x⟩

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] in
theorem chartCover_of_measure (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : ∀ {f : ℝ → X} {s : Set ℝ}, SmoothOn ⊤ f s → μ (f '' s) = 0) :
    Nonempty (FiniteChartCover X) := by
  have hc : univ ⊆ ⋃ T ∈ {T : ConvexChart X | T.Smooth}, T.openBallImage := by
    intro x _
    obtain ⟨T, h₁, h₂⟩ := exists_convexChart x
    exact mem_iUnion₂.mpr ⟨T, h₁, h₂⟩
  obtain ⟨tiles, hs, hf, hcover⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun T _ => T.open_openBallImage) hc
  exact ⟨{
    μ := μ
    curve := h
    charts := tiles
    finite := hf
    cover := fun x => by simpa only [mem_iUnion, exists_prop] using hcover (mem_univ x)
    smooth := fun h => hs h
  }⟩

local notation "E" => Rn 4
local notation "J" => Set.Icc (0 : ℝ) 1

private theorem smooth_line_joint :
    Smooth ⊤ (fun p : (E × E) × ℝ => AffineMap.lineMap p.1.1 p.1.2 p.2) := by
  apply smooth_iff.mpr
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

theorem smooth_line (z w : E) : Smooth ⊤ (fun t : ℝ => AffineMap.lineMap z w t) := by
  have h := smooth_line_joint.comp ((smooth_const (y := (z, w))).prodMk (smooth_id (X := ℝ)))
  exact h

namespace ConvexChart.Smooth

variable {T : ConvexChart X}

omit [Model X E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem smoothOn_edge_joint (h : T.Smooth) :
    SmoothOn ⊤ (Function.uncurry T.chartSegment) ((T.image ×ˢ T.image) ×ˢ J) := by
  let s := (T.image ×ˢ T.image) ×ˢ J
  have ha := h.coord.comp (smoothOn_fst (u := s)).fst (fun _ h => h.1.1)
  have hb := h.coord.comp (smoothOn_fst (u := s)).snd (fun _ h => h.1.2)
  have hl := smooth_line_joint.comp_smoothOn ((ha.prodMk hb).prodMk smoothOn_snd)
  have hc := h.back.comp hl (fun _ h => T.line_target h.1 h.2)
  exact hc

omit [Model X E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem smoothOn_edge (h : T.Smooth) {p : X × X} (hp : p ∈ T.image ×ˢ T.image) :
    SmoothOn ⊤ (T.chartSegment p) J := by
  have hc := h.smoothOn_edge_joint.comp ((smoothOn_const (y := p) (s := J)).prodMk smoothOn_id)
    (fun _ ht => ⟨hp, ht⟩)
  exact hc

end ConvexChart.Smooth

namespace FiniteChartCover

variable (y : FiniteChartCover X)

omit [Model X E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem segmentImage_null (T : ConvexChart X) (h : T ∈ y.charts) (z w : E) :
    y.μ (T.segmentImage z w) = 0 := by
  apply y.curve
  exact (y.smooth h).back.comp (smooth_line z w).smoothOn (fun _ h => h)

omit [Model X E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] in
theorem ae_ne (q : X) : ∀ᵐ x ∂y.μ, x ≠ q := by
  apply ae_iff.mpr
  refine measure_mono_null ?_ (y.curve (s := univ) (smoothOn_const (y := q)))
  exact fun x h => ⟨0, trivial, (not_not.mp h).symm⟩

end FiniteChartCover

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
