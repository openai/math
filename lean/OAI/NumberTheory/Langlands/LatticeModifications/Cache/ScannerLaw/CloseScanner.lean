module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.ScanProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.OracleLaw.CloseOracle
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
Closure signature.

Proof of ScannerLaw, by
OracleLaw and positive probe-sky test.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

theorem ScannerLaw.proved : ScannerLaw := by
  have := OracleLaw.proved
  have := Flight.SkyAPI.proved
  have := Flight.SkyCalmAPI.proved
  exact scannerLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
