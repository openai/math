module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LoosePaint

/-! # Rail from strict to loose -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest
open Emission Supply Licence

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  (h : PairL P s π)

def PairL.rail (h : PairL P s π) : Rail (stock P π).test (stock P π).testL where
  f := (stock P π).inclusion.f
  rank _ := rfl
  label _ := rfl
  F := h.comparison.choose
  comm := h.comparison.choose_spec.2

theorem PairL.roll_rail (Y : Mint P.heart) :
    ((rollL P π).post Y.up).via h.rail.f = (roll P π).post Y.up :=
  congrArg (·.post Y.up) h.restrict

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
