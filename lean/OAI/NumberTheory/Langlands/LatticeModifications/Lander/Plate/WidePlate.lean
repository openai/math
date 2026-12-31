module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WideService

/-!
# WideService of a Plate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate

open Rush Supply Emission
variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {P : Nat.Primes} {l : g.Scope P}
variable {L : Ac.{0}} [Tensor L]
variable {S : Script}

open ArithmeticShtukas

variable {C : Costumer L}

abbrev wideFilm (p : Plate l C S) : WideFilm l L S where
  reel := p.actor.track 0 p.win.view
  ask := p.ask

abbrev wideService (p : Plate l C S) : WideService g L P :=
  ⟨l, S, p.wideFilm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate
