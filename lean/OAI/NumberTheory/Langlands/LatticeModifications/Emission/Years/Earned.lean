module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Dual
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full

/-! # Licence at a station -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Licence Bonus Supply PIT Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable (x : Years K T) (U : UFrame I) (s : ℕ → ℕ) (F : Face) (m : T.Records)

/-- Licence checkpoint [D]. -/
structure Earned : Prop extends x.Domestic U s F m where
  pin_wire (w : ∀ᶠ i in U.f, (x i).Wide) (c : Seal.Mode) :
    let V := x.venue U c F m
    Pinned c V.C V.P.price ((x.screen U F m).key c)
  official :
    let P := Port.mk x U F m
    ∃ g : P.Extension, g.Certified ∧ Port.Extension.Full P g s

variable {x U s F m}

theorem Age.earns [ZenithLaw] [Forge.DialLaw] [CastLaw] [CanvasLaw] [HallLaw]
    [EdenLaw] [Bonus.Law] [FullTest.PaintLaw]
    {p d} (h : x.Age U p s d F m) :
    x.Earned U s F m where
  contents_realizable := ⟨_,(x.contents U).master.toGood⟩
  domestic c _ y := h.domestic c y
  pin := h.pin
  pin_wire := h.pin_wire
  official := Port.Extension.exists_full h

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
