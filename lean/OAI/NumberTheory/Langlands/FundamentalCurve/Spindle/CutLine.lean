module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ReelEnd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleAPI.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Furnace.FurnaceBloom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmCabinet
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraLit

/-!
# Spindle final assembly
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open ArithmeticIntersections Var Mirror Entangle
open scoped Ac

theorem splice_final [EnergyTheory.{0}] [LimAPI.{0,0,0}] [RadioAPI] [StopAPI]
    (cmp : Pin.ComparisonTheorem) (endgame : ReelEnd) : SpindleAPI where
  print := by
    intro M R T L _ _ _ _ _ G _ _ _ N _ _ _ _ J V _ s D b r H π _ program valid linear
    let : Booth r.stage := ⟨valid.laws,valid.stable⟩
    let : Axial r.stage := ⟨valid.ax⟩
    obtain ⟨mix,play⟩ := RadioAPI.realize program
    have stove : Furnace H := ⟨valid.pinned,mix,cmp⟩
    refine ⟨stove.bloom,?_⟩
    intro Λ _ _ _ τ I U _ X e cloud
    obtain ⟨unit,band,g,fair⟩ := cloud
    obtain ⟨Y,pp,hub,fits,sing⟩ := play U e band fair.valid unit
    let a : Camera U Λ H := ⟨X,e,τ,band,g,pp.Z,pp.G,unit,fair,fits,stove⟩
    let p : a.Harbor (amber (double U V) R Y) := ⟨pp.hub,pp.pivot⟩
    have lin : pp.hub.Linear := by rw [hub]; exact linear U
    obtain ⟨d,studio,finished,ready,cell,land⟩ := endgame p lin
    obtain ⟨k,h⟩ := sing a.tuned
    refine ⟨_,double U V,inferInstance,Y,pp,d,k,lin,ready,finished,?_,cell,land⟩
    obtain ⟨_,q⟩ := program.ready
    rw [studio]
    exact p.receive (fun _ _ _ => q.clear) h

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
