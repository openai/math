module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeFinale
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure.DetectClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.Fr.API.Full

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

attribute [local instance]
  haveTrajectory haveLocale
  Compression.Closure.spliceAPI Compression.Closure.thermalAPI
  Compression.Closure.thermalNaturalAPI Compression.Closure.readAPI
  Compression.Closure.realAPI Compression.Closure.detectorAPI
  ShellProof.shellAPI ShellProof.playedAPI ShellProof.fatAPI ShellProof.shellBaseAPI
  Digit.shellAPI Fr.API.proved

public theorem negativeAPI : NegativeAPI := by
  exact negativeAPI_cond

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
