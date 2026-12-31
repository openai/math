module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Payment

/-!
# Ordinary assays through the calendar

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Pad Bursary Inspector Observance LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

namespace Foyer


namespace Booked

variable {s : Foyer P I} {j x A n} (b : s.Booked j x A n)

structure Leaf (i : I) : Prop where
  ok : b.stay.Charges A n i
  word : s.letters A i = glyph s.deck A i
  word_pay : glyph s.deck A i = (A i).pay.withZoom (enlarger s.deck i)
  pay : (A i).pay.Nonempty
  badges : (A i).pay ⊆ (s.deck.tray i).badges
  slots : (A i).pay.slots = s.G.slots
  palette : (A i).pay.face ⊆ s.G

structure Page (i : I) : Prop extends b.Leaf i where
  fixed : ∀ᶠ k in (s.deck.epoch.inn i).f, A k = A i ∧ b.Leaf k
  issued : Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0
    (glyph s.deck A) (A i).pay (enlarger s.deck)
  agrees {B z} :
    Filigree.Ticket (s.deck.epoch.inn i) s.G 1 0 (glyph s.deck A) B z →
      B = (A i).pay ∧ ∀ᶠ k in (s.deck.epoch.inn i).f, s.letters A k = B.withZoom (z k)

lemma pages : ∀ᶠ i in s.U.f, b.Page i := by
  have h : ∀ᶠ i in s.U.f, b.Leaf i := by
    filter_upwards [charges b, b.medal.receipts, b.medal.slots, b.medal.allowed.valid]
      with i g rc sl valid
    refine ⟨g, g.agree, rc.cash, ?_, ?_, sl, rc.on.face⟩
    · exact Finset.image_nonempty.mp (show (A i).pay.slots.Nonempty from
        sl.symm ▸ b.stay.nonempty.image _)
    · exact g.plain.badges (b.stay.valid.tray_names i) valid
  filter_upwards [h, s.deck.epoch.eventually_iff.mp h, b.medal.receipts,
    b.medal.tickets (q' := 1) b.live (by norm_num) (by norm_num)]
    with i a c rc t
  refine ⟨a, rc.fixed.and c, t, ?_⟩
  intro B z t'
  constructor
  · obtain ⟨_, e', e⟩ := (t'.eqn.and t.eqn).exists
    simpa using congrArg Sigils.forget (e'.symm.trans e)
  · filter_upwards [c, t'.eqn] with k r e using r.word.trans e

end Booked

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
