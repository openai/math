module
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Pot
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.VaseProof
import OAI.NumberTheory.Langlands.LatticeModifications.Single.MotionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Single.NarrowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Single.PetalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open scoped AG.Concrete Concrete
open _root_.Filter

theorem vase [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Vase t.W t.r t.d := by
  filter_upwards [Solo.weather] with t h
  let := h.1
  let := Solo.Morning.proved t.W
  let := Single.petalAPI
  let := Single.narrowAPI
  let := Single.motionAPI
  exact vase_of

theorem pot [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, Pot t.W t.r t.d := by
  refine Eventually.of_forall fun t => ?_
  let := Solo.Morning.proved t.W
  let := Single.petalAPI
  let := Single.paletteMotionAPI
  exact pot_of

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
