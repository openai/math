module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NarrowAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Narrow.Install
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure.TwiceClosure

/-!
# Narrow closure for Paper 4 §36
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

theorem narrowAPI : NarrowAPI := by
  have := ShellProof.shellBaseAPI
  have := ShellProof.shellAPI
  have := Compression.Closure.realAPI
  have := Compression.Closure.readAPI
  have := Compression.Closure.structuralAPI
  have := Compression.Closure.padAPI
  have := Compression.Closure.thermalAPI
  have := Compression.Closure.twiceAPI
  exact Narrow.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
