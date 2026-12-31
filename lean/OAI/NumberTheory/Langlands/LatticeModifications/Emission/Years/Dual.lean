module

public import OAI.NumberTheory.Langlands.LatticeModifications.LicencePin
import OAI.NumberTheory.Langlands.LatticeModifications.Grant
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-! # Minimal domestic licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open Licence Supply PIT

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable (x : Years K T) (U : UFrame I) (s : ℕ → ℕ) (F : Face) (m : T.Records)

/-- Dual-use paid roof or other domestic station. -/
structure Vetted : Prop where
  production : ((x.stage U).bill F m).Production F.cone (F.light s)
  ruler : Nonempty (((x.stage U).bill F m).test.Pencil (F.degrees s) (F.window F))

structure Domestic : Prop where
  contents_realizable : ∃ Y : Mint (x.contents U), Y.Good 1
  domestic (c : Seal.Mode) {Y : Mint (x.contents U)} (y : Y.Good 1) :
    let B := (x.stage U).bill F m
    let V := x.venue U c F m
    Canonical (F.degrees s) B.test B.seeds Y.metal (B.roll.post Y.up)
      c V.C V.P.price ((x.scene U F m).gen c)
  pin (c : Seal.Mode) :
    let V := x.venue U c F m
    Pinned c V.C V.P.price ((x.scene U F m).gen c)

variable {x U s F m}

theorem Vetted.exhibit [CastLaw] [CanvasLaw] (h : x.Vetted U s F m) :
    x.Domestic U s F m where
  contents_realizable := ⟨_,(x.contents U).master.toGood⟩
  domestic c _ y := h.production.valid.canonical (F.axis_licence h.ruler.some) rfl y c

  pin c := by
    have r : (x.scene U F m).Ready := h.production.valid.ready
    exact ⟨fun _ => r.complete c,
      fun a f f' i => r.unique a ⟨i,f⟩ ⟨⟨CategoryTheory.Iso.refl _⟩,f'⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
