module

public import OAI.NumberTheory.Langlands.LocalMarks
import OAI.NumberTheory.Langlands.ThermometerLift
import OAI.NumberTheory.Langlands.IsGeoLine.LineInfinity
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.BT.CAT

/-! # Meter of a line in a cell -/

public section

universe u
namespace OAI.NumberTheory.Langlands

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C]
variable [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}
variable {L : LForm P} {f : ℝ → L.Cell}

namespace IsGeoLine

theorem exists_marks (h : IsGeoLine f) : ∃ m : Meter (Sb P) ℝ, m.Marks f := by
  have := BT.cat L.Cell
  have e : L.velocity.symm 0 = 0 := by
    rw [← L.velocity_zero, IsometryEquiv.symm_apply_apply]
  have opp : L.velocity.symm (titsEnd f) + L.velocity.symm (titsBack f) = 0 := by
    rw [← Score2.coneAdd_eq]
    apply ConeOpposite.of_dist_eq
    · rw [← e, L.velocity.symm.dist_eq, L.velocity.symm.dist_eq, h.opposite.radius_eq]
    · rw [← e, L.velocity.symm.dist_eq, L.velocity.symm.dist_eq, h.opposite.dist_eq]
  have ho : (L.velocity.symm (titsEnd f)).toScore +
      (L.velocity.symm (titsBack f)).toScore = 0 := congrArg Score2.toScore opp
  obtain ⟨m, hp, hn⟩ := Meter.exists_score ho
  exact ⟨m, h, hp.symm, hn.symm⟩

noncomputable def meter (h : IsGeoLine f) : Meter (Sb P) ℝ :=
  h.exists_marks.choose

theorem meter_marks (h : IsGeoLine f) : h.meter.Marks f := by
  exact h.exists_marks.choose_spec

end OAI.NumberTheory.Langlands.IsGeoLine
