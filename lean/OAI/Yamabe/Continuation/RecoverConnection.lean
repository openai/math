module

public import OAI.Yamabe.Continuation.ParallelTransport
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.RadialGauge
import OAI.Yamabe.Manifolds.Bundle.RadialCenter

namespace OAI

/-!
# From transports to connections

If two connections have the same edge transports, pull back to each chart convex chart
and form radial frames there by transport from any chosen point in the convex chart.
These frames agree, and both potentials are zero at that point. Hence the two
pullback connections are equal.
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
  {G : Type} [Group G] [MetricSpace G] [Space G] [LieGroup G]
  [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
  {H : Type} [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H] [T2Space H]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "E" => Rn 4
local notation "J" => Set.Icc (0 : ℝ) 1

namespace ConvexChart

variable {P : Bundle X G} {A B : Connection X G} {T : ConvexChart X}

section

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ
    G]

private theorem conn_eq_of_pull (hT : T.Smooth) {x} (hx : x ∈ T.image)
    (h : Connection.pullWithin T.back T.target A (T.coord x) = Connection.pullWithin T.back T.target B (T.coord x)) :
    A x = B x := by
  have hs := uniqueDiffOnLeaves_of_isOpen T.open_image
  have he : EqOn (T.back ∘ T.coord) id T.image := fun _ h => T.back_coord h
  have hd := diffWithin_comp (f := T.coord) hx hs
    ((hT.back _ (T.map_coord hx)).of_le le_top) ((hT.coord _ hx).of_le le_top)
    (fun _ h => T.map_coord h)
  rw [diffWithin_congr_on hx he, diffWithin_id hx hs] at hd
  rw [Connection.pullWithin, Connection.pullWithin, T.back_coord hx] at h
  have := congrArg (· ∘L diffWithin T.coord T.image x) h
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ← hd] at this
  exact this

private theorem radial_eq (hT : T.Smooth) (P : Bundle X G) (A : Connection X G)
    {x} (hx : x ∈ T.image) {z} (hz : z ∈ T.target) :
    (P.pull T.back).radial (Connection.pullWithin T.back T.target A) (T.coord x) z =
    P.parallelTransport A (T.chartSegment (x, T.back z)) := by
  have he : T.chartSegment (x, T.back z) =
      T.back ∘ (AffineMap.lineMap (T.coord x) z : ℝ →ᵃ[ℝ] E) := by
    unfold ConvexChart.chartSegment
    dsimp only
    rw [T.coord_back hz]
    rfl
  rw [he]
  apply Bundle.parallelTransportAlong_pullWithin (uniqueDiffOnLeaves_of_isOpen T.open_target) (hT.back.of_le le_top)
    ((smooth_line _ _).of_le le_top).smoothOn
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => T.convex_target.lineMap_mem (T.map_coord hx) hz ht

private theorem radial_zero (hT : T.Smooth) (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A)
    {z} (hz : z ∈ T.target) :
    let Q := P.pull T.back
    let a := Connection.pullWithin T.back T.target A
    Q.potentialWithin (Q.radial a z) a T.target z = 0 := by
  intro Q a
  have hs := uniqueDiffOnLeaves_of_isOpen T.open_target
  have hQ : Q.RegularOn ⊤ T.target := hP.pull_smoothOn hT.back
  have ha : Q.SmoothConnectionOn ⊤ a T.target := fun y hy =>
    Bundle.SmoothConnectionWithin.pullWithin (f := T.back) (hA _) hy hs uniqueDiffOnLeaves_univ
      ((hT.back y hy).of_le le_top) (mapsTo_univ _ _) (hP.of_le le_top _)
  exact ha.potentialWithin_radial_center hs (hQ.of_le le_top) (T.convex_target.starConvex hz) le_top hz

end

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ
    G] in
/-- The connection at x is determined by transports from x. -/
theorem eq_of_parallelTransport (hT : T.Smooth) (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A)
    (hB : P.SmoothConnection ⊤ B)
    {x} (hx : x ∈ T.openBallImage)
    (he : ∀ y ∈ T.openBallImage, P.parallelTransport A (T.chartSegment (x, y)) = P.parallelTransport B (T.chartSegment (x, y))) :
    A x = B x := by
  have hx' := T.openBallImage_image hx
  apply conn_eq_of_pull hT hx'
  let z := T.coord x
  let Q := P.pull T.back
  let a := Connection.pullWithin T.back T.target A
  let b := Connection.pullWithin T.back T.target B
  have hz : z ∈ T.target := T.map_coord hx'
  have hr : Q.radial a z =ᶠ[𝓝[T.target] z] Q.radial b z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (T.openBallImage_coord hx))]
      with w hw
    exact (radial_eq hT P A hx' (T.ball_target hw)).trans
      ((he _ ⟨w, hw, rfl⟩).trans (radial_eq hT P B hx' (T.ball_target hw)).symm)
  have hp : Q.potentialWithin (Q.radial a z) a T.target z = Q.potentialWithin (Q.radial a z) b T.target z :=
    (radial_zero hT hP hA hz).trans
      ((Bundle.potentialWithin_congr hz hr rfl).trans (radial_zero hT hP hB hz)).symm
  exact Bundle.potentialWithin_inj.mp hp

end ConvexChart

namespace TransportData

variable {r : TransportData X G H V} {P Q : Bundle X G} {A B : Connection X G} {a b : X → V}

omit [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [Boundaryless X] in
/-- Separation of smooth fields. -/
theorem gauge_of_zero [CompactSpace G] (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hr : P.push r.rot = Q.push r.rot)
    (hA : P.SmoothConnection ⊤ A) (hB : Q.SmoothConnection ⊤ B)
    (ha : (P.push r.rep).SmoothSection ⊤ a) (hb : (Q.push r.rep).SmoothSection ⊤ b)
    (h : r.matchingDistance (transportValues P A a) (transportValues Q B b) = 0) :
    ∃ g, P.SmoothBundleMap Q ⊤ g ∧ (∀ x, r.rot (g x) = 1) ∧
      (∀ x, r.rep (g x) (a x) = b x) ∧ P.gauge Q g A = B := by
  obtain ⟨g, hg, he⟩ := exact_of_zero hr (r.smoothTransport_emit hP hA ha) (r.smoothTransport_emit hQ hB hb) h
  refine ⟨g, hg, he.rot, he.vertex, ?_⟩
  have hC : Q.SmoothConnection ⊤ (P.gauge Q g A) := fun x =>
    Bundle.SmoothConnectionWithin.gaugeWithin (hA x) (mem_univ _) uniqueDiffOnLeaves_univ (hP.of_le le_top x) (hQ.of_le le_top x)
      (hg.of_le le_top x)
  funext x
  obtain ⟨T, hT, hx⟩ := r.cover.cover x
  refine ConvexChart.eq_of_parallelTransport (r.cover.smooth hT) hQ hC hB hx fun y hy => ?_
  have h' := r.edge_gauge hP hQ isOpen_univ (n := ⊤) (A := A) (fun x _ => hA x)
    (hg.of_le le_top).smoothBundleMapOn (B := P.gauge Q g A) (fun _ _ => rfl) hT (p := (x,y))
    ⟨T.openBallImage_image hx, T.openBallImage_image hy⟩ (mapsTo_univ _ _)
  exact mul_right_cancel (h'.symm.trans (he.edge T hT _ ⟨hx, hy⟩))

end TransportData

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
