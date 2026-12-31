module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Station
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-! # Gale law activation -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

universe u
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {f : Fleet R p}

theorem Fleet.SweepLaw.cyclones (hs : f.SweepLaw.{u}) (l : S.Scope p) :
    f.Cyclones.{u} l := by
  have := haveTrajectory
  have := Gale.tourAPI
  intro I
  exact Chisel.cyclones hs l

end OAI.NumberTheory.Langlands.LatticeModifications
