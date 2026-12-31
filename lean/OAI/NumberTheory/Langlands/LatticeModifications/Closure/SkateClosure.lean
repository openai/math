module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Skaters.Glacier
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Lockstep
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Backing
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Showtime
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Ballet.IceDance
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.SoloBox
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.HijackClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead

/-! Closure for Skaters. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Point Terrain Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}]
  {a a' : Antenna S B b f t}

attribute [local instance]
  haveTrajectory haveLocale Campus.Close.feedbackKit Rates.Close.agencyAPI Rates.negativeAPI

theorem skaters (left : a.o.Lockstep a.l) (right : a'.o.Lockstep a'.l)
    (pair : a.Matched a') : a.Skaters a' := by
  have beam : Antenna.PerBeam S := by
    intro p l q s x y depth k box pos g e d order t j ht width
    refine FieldSetup.Scope.Quake.Site.see_box_at box pos e order ht k ?_
    intro i h
    apply width
    cases i <;> exact h
  exact (a.ballet a' beam (Antenna.backed left) (Antenna.backed right) pair
    (fun _ => FieldSetup.Scope.Quake.Anvil.ahead _) (Antenna.ballerina (@hijack _ _ _ _ _ a.l t))).skaters

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
