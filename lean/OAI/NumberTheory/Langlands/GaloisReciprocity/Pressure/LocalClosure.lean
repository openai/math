module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.PressureTheorem.LocalAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.PumpClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Launch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Baseline.Result
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.LocalClosure

/-!
# Price comparison assuming only the annular guarantees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open Annuli

theorem pressure_theorem [Pricer] (h : ∀ p [Fact (Nat.Prime p)], Guarantees p Venue.Physical) :
    PressureTheorem := by
  have : ∀ p : Nat.Primes, LExt.Theory p := fun _ => LExt.theory _
  have := Probe.rentAPI
  exact pressure_from_fare (fare_law Baseline.result h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

