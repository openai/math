module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
import OAI.NumberTheory.Langlands.LatticeModifications.Grant

/-! # Domestic charter of a Year station -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Supply.Face

open Licence

/-- A window pencil supplies the axis clause of the charter. -/
theorem axis_licence (F : Face) {d : F → ℕ} {S : Test F} (p : S.Pencil d (F.window F)) :
    Axis d S := by
  refine ⟨_,?_,?_,⟨p⟩⟩
  · intro x
    rw [Lab.Stencil.label,window_mat,extendTo_self]
    exact zero_add x
  · intro z
    rw [window_route, route_self]
    rfl

end Supply.Face

namespace Emission.Years

open Licence Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}

variable (x : Years K T) (U : UFrame I)

/-- Coefficients of the stage readings: step of year hearts. -/
abbrev contents := Heart.step U (fun i => (x i).lamp.H)

theorem bill_contents (F : Face) (m : T.Records) :
    ((x.stage U).bill F m).reader.heart = x.contents U := rfl

variable {x U} {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U} {F : Face} {m : T.Records}

variable [ZenithLaw] [Forge.DialLaw] [CastLaw] [CanvasLaw]


/-- The station is an authentic priced sealing for its internal tester
presentation and graph. Any normalized realization of the raw readings
may be used. -/
theorem Age.domestic (h : x.Age U p s d F m) (c : Seal.Mode)
    {Y : Mint (x.contents U)} (y : Y.Good 1) :
    let B := (x.stage U).bill F m
    let V := x.venue U c F m
    Canonical (F.degrees s) B.test B.seeds Y.metal (B.roll.post Y.up)
      c V.C V.P.price ((x.scene U F m).gen c) :=
  (ZenithLaw.polished h).toProduction.valid.canonical
    (F.axis_licence (((h.ready (A := F) (fun _ => id)).calibrated h).pencil)) rfl y c

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
