module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Literal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Timing shared appointments

Joint Seat appointments across any finite nonempty roster. For any
such appointment the actual rows can all run through the **literal**
projection (`RankDeck.realize`). At any choice of widths (even by row);
in particular any constants ≥1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack

open ArithmeticIntersections Arith Supply Filter Solo

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {R : Type}

variable {p : Pack W R} {g : Face} {I : Type} {U : UFrame I}
  {d : Deck U} {m : (p.seat.script.theme I).Records}

/-- The very same Seat agenda across rows. -/
theorem follows {x : R} (h : (p.pulp x).RankDeck g d m) (y : R) :
    (p.pulp y).RankDeck g d m :=
  ⟨⟨h.ne, h.under, h.covers⟩, h.ok⟩

variable [Diplomatic W] [Finite R] [Nonempty R]

/-- Shared Seat appointments covering the requested slot. -/
theorem Sent.all (s : p.Sent)
    (ne : g.Nonempty) (under : d.Under p.face) (covers : d.Covers g) :
    ∃ m : (p.seat.script.theme I).Records, ∀ x, (p.pulp x).RankDeck g d m := by
  obtain ⟨x⟩ := ‹Nonempty R›
  have ok := Theme.Patch.ok_button under.valid ((s.viable x).can under)
  exact ⟨_, follows (x := x) ⟨⟨ne, under, covers⟩, ok⟩⟩

/-- In particular at a unary ceremony on Rush time.
Use also with g a broad slot, hence covering all desired narrower ones. -/
theorem Sent.sync (s : p.Sent) (ne : g.Nonempty) (sub : g ⊆ p.face) :
    ∃ (d : Deck Rush.frame) (m : (p.seat.script.theme Rush.Index).Records),
      ∀ x, (p.pulp x).RankDeck g d m := by
  let t : Card Rush.frame := ⟨Rush.tempo, g, 0⟩
  have valid : t.tempo.Valid := standardLaw.main_valid.play _
  refine ⟨{t}, s.all ne ⟨Deck.valid_singleton t valid, Finset.singleton_nonempty _, ?_, ?_⟩ ?_⟩
  · intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact ne
  · intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact sub
  · intro c hc
    obtain rfl := Finset.mem_singleton.mp hc
    exact Finset.Subset.refl g

end OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack
