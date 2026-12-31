module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Ticket
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Trail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Road

/-!
# Issuing tickets

Boundary between literal tile implementation and timing arguments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Logic.Langlands.Pulse

/-- Track test: from a stock of frames, can land on the target lens. -/
def Contest [Scope] [Clock] (M : Mission) (d : ℕ) (t : ∀ [Tick], Ticket)
    (shallow : Prop) (κ : HR) : Prop :=
  ∀ {L : ∀ [Tick], Mill}
    (_ : Clear (t.arena M d) L t.Δ) (_ : Aim (t.arena M d) L t.shot)
    {C : ∀ [Tick], Climate L.S} {A : ∀ [Tick], Alphabet}
    {D : ∀ [Tick], Drum A} {J : Type} [Fintype J] [Nonempty J]
    {Q : ∀ [Tick], Kit (t.arena M d) L D J} {ε : HR},
    ε ≼ₙ ink (t.bill d) →
    Stock C Q ε →
    Fine D κ ε →
    (shallow → ∃ _ : ∀ [Tick], AddCommGroup A, Tilt C Q ε) →
    Passes C Q t.shot κ

structure Issuer (M : Mission) : Prop where
  good : {p | ¬ M.good p}.Finite
  redeem [Scope] [Clock] {d : ℕ} {t : ∀ [Tick], Ticket} {shallow : Prop} {κ : HR}
    (r : Round M d t shallow κ) (w : Contest M d t shallow κ) : Landed M d t κ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
