module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive

/-!
# Working sites: visible face on an admissible deck

Aperture issues independent. On the donor side we always ask for at
least unit width. The donor plate depends on a proof `pol`; the deck
criteria do not.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

namespace Donor

variable [VelocityKit.{0}]
variable (D : Donor W) (pol : D.act.Polished)

abbrev plate := D.act.plate pol W.shop D.l
abbrev film := (D.plate pol).film

end Donor

namespace Pulp

variable (P : Pulp W) {I : Type} {U : UFrame I}

structure OnDeck (g : Face) (d : Deck U) : Prop where
  ne : g.Nonempty
  under : d.Under P.face
  covers : d.Covers g

lemma OnDeck.sub {P : Pulp W} {g : Face} {d : Deck U}
    (h : P.OnDeck g d) : g ⊆ P.face :=
  h.under.covered h.covers

/-- Rank (seat) deck and solution. -/
structure RankDeck (g : Face) (d : Deck U) (m : (P.seat.script.theme I).Records) : Prop
    extends P.OnDeck g d where
  ok : (P.patch I).OK d m

variable [VelocityKit.{0}]

/-- Actual (donor) deck and solution, at the indicated widths. -/
structure ActDeck (g : Face) (d : Deck U) (m : (P.script.theme I).Records)
    (w : I → ℝ) : Prop extends P.OnDeck g d where
  ok : (P.target I).OK d m
  wide : ∀ᶠ i in U.f, 1 ≤ w i

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
