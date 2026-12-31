module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.Ampacity
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-! # Bridge activation closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  haveCastLaw haveCanvasLaw
  PIT.openWater PIT.bareHand

open Emission Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

theorem Emission.Years.roof_green
    (h : ((x.stage U).bill F m).Production F.cone (F.light s))
    (a : x.scenery.Valid U) (dock : Bare.Dock (m.station U F) (x.lamp m))
    (fl : unitFloor (m.station U F) (x.lamp m)) (c : Seal.Mode) :
    ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c) := by
  exact Years.green_bridge h a dock fl c

end OAI.NumberTheory.Langlands.LatticeModifications
