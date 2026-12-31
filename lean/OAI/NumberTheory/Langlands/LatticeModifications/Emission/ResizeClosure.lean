module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RoundLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ReroleLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.SquareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Glove
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Whirl
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Round
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rerole
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Square
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseAlbum
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Resize closures

Closure wiring; results subject to upstream proofs and CI.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

attribute [local instance]
  PIT.Forge.DialLaw.proved
  DayLaw.proved
  haveCanvasLaw
  haveCastLaw
  bareDepotLaw
  haveHallLaw
  haveAlbumLaw
  haveEdenLaw
  Lab.BookLaw.proved
  Price.InitialAPI.proved
  sealLaw
  Test.rfLaw

public theorem enlargeOk : EnlargeLaw := by
  exact realizeEnlarge

attribute [local instance] enlargeOk

public theorem shrinkOk : ShrinkLaw := by
  exact realizeShrink

attribute [local instance] shrinkOk

public theorem roundOk : RoundLaw := by
  exact realizeRound

public theorem reroleOk : ReroleLaw := by
  exact realizeRerole

public theorem enlargeSquareOk : EnlargeSquareLaw := by
  exact giveEnlargeSquareLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
