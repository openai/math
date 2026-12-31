module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.ScopeLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.ScopeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Closures
import OAI.NumberTheory.Langlands.LatticeModifications.CloseFasten
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear

open PIT Emission Antennas

theorem ScopeLaw.proved : ScopeLaw := by
  have := haveMicLaw
  have := haveRailLaw
  have := haveBeamLaw
  have := haveFastenLaw
  have := enlargeOk
  have := bareDepotLaw
  exact scopeLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
