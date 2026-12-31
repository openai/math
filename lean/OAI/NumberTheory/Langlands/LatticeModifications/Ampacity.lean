module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationCrop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip.Electrode
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float

/-! # Bare solver activation -/

@[expose] public section

noncomputable section


-- Control defeq costs on year nested venues.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Emission Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {s : ℕ → ℕ} {F : Face} {m : T.Records}

variable [CastLaw] [CanvasLaw] [OpenWater] [Bare.Hand]

theorem Emission.Years.green_bridge
    (h : ((x.stage U).bill F m).Production F.cone (F.light s))
    (a : x.scenery.Valid U) (dock : Bare.Dock (m.station U F) (x.lamp m))
    (fl : unitFloor (m.station U F) (x.lamp m)) (c : Seal.Mode) :
    ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c) := by
  let B := (x.stage U).bill F m
  have k := dock.aboard
  have g : B.ClearView (x.viewer m) :=
    ⟨k,dock.depth,dock.factor,fun _ w => Bare.Hand.bounded dock w.swarm,rfl⟩
  have y : B.Moonlight (x.viewer m) :=
    Playbill.moonlight_glass rfl g.glass fun _ _ e => g.bounded <|
      (h.toStocked.lit e).valuable k.pad h.basic.heading
  have t : B.GreenThumb (Turnip.volts (x.lamp m) (m.station U F)) :=
    y.green h.toSetup h.basic.heading k (fun _ _ v => v.green) (fun _ _ e => e)
  exact h.green c t ⟨h.basic.guard,a.regionSeed⟩
    (.mk_stocked h.basic.stock a.rolesSeed.has)
    (Turnip.volts_strong (H := B.grove.hedge) k.toFoundation fl a.regionSeed rfl)

omit [Serre.Available] in
theorem makeEden [ZenithLaw] : EdenLaw where
  green a := Years.green_bridge
    (ZenithLaw.polished a).toProduction a.scenery a.dock a.floor

end OAI.NumberTheory.Langlands.LatticeModifications
