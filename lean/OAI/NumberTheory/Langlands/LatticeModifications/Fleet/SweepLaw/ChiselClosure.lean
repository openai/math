module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesStudio
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Craft
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Slope.LiftProof

/-! # Chisel theorem activation -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

universe u
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {f : Fleet R p}

theorem Fleet.SweepLaw.chisels (hs : f.SweepLaw.{u}) (l : S.Scope p) :
    f.Chisels.{u} l := by
  have := haveTrajectory
  have := Gale.tourAPI
  have := Wall.matchAPI
  intro I
  exact Chisel.chisels FieldSetup.Scope.Quake.axisAPI Slope.liftLaw Slope.kit hs l

theorem Fleet.SweepLaw.studio (hs : f.SweepLaw.{u}) (l : S.Scope p) :
    f.Studio.{u} l := by
  have := haveTrajectory
  have := Gale.tourAPI
  have := Wall.matchAPI
  intro I
  exact Chisel.studio FieldSetup.Scope.Quake.axisAPI Slope.liftLaw Slope.kit hs l

end OAI.NumberTheory.Langlands.LatticeModifications
