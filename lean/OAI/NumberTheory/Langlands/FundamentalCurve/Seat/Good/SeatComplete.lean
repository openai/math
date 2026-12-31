module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Semicontinuity.Basic

/-! # Length completeness of the horizontal category -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}

theorem Good.complete [R.Coherent] {s : Seat F} (hs : s.Good) : LengthComplete s.H := by
  refine lengthComplete_iff.mpr fun X => ?_
  have hi : Isometry (s.g.sub (X := X)) := Isometry.of_dist_eq fun x y => by
    rw [Sb.dist_eq, Sb.dist_eq]
    exact hs.scales.sbDist_eq _ _
  let A := s.emb.bundle X
  have hr : Set.range (s.g.sub (X := X)) = A.d ⁻¹' Set.Ici 0 := Set.ext fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      exact (show A.d _ = 0 from hs.clear_g_sub x).ge
    · exact fun hy => hs.closed y (((hs.neutral X).nonpos y).antisymm hy)
  rw [completeSpace_iff_isComplete_range hi.isUniformInducing, hr]
  exact ((Coherent.usc A).isClosed_preimage 0).isComplete

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
