module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MixerAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.MixerBuild
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.RaySteam.Provider
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

/-!
Mixer closure for Paper 4 §36.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

theorem mixerAPI : MixerAPI := by
  have := Digit.api
  have : ∀ p : Nat.Primes, Fr.API p := fun p => Fr.api _
  have := Compression.Closure.realAPI
  have := Compression.Closure.readAPI
  have := Compression.Closure.patchAPI
  have := Compression.Closure.structuralAPI
  have := ShellProof.shellAPI
  have := ShellProof.shellBaseAPI
  exact Sprayer.mixer_of_inputs RaySteam.fee

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
