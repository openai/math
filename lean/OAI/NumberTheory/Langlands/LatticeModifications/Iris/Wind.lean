module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Advance
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer
public import OAI.NumberTheory.Langlands.LatticeModifications.Province

/-!
# Visibility activation, geometric part

Fix the site LHS color, or RHS for increments (same pigment).
Earnings are supplies at fees on the province. These are taken to
fees on the physical *pair* (strings/labels of **one** slot).

Ask for good weather at a bid `b`. This says: pick the avenue,
sharpen bid if needed, and run the geometric engine for any positive
cap cutoff, ambient mask. At these choices, the physical Country
has working rays (`Sunny`); it has *coverage* `Pledge` for aperture
earnings (centers fixed before cutoff), criterion `Beats` for
transport, link overlap for contact, damage criterion for thin
masks.

Dealer service at a given site is `Wind`: good weather for every
pigment as soon as bid wins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
variable (a : Airspace s) (P : Province l) (u : S.clock.Pigment → ℝ)

/-- Fee on the physical site. -/
abbrev here (s : Spire l) (P : Province l) (f : P.O.Fee) : Fee s.q.Pair :=
  f ∘ P.site s.q

def plaza : a.hill.Shop where
  μ := Hill.weight l
  vol := Hill.volume
  well := a.hill.well
  scale := 1
  gross := P.O.gross u
  earns x h c := ∃ f, P.O.Live (x • u) f ∧ here s P f = h ∧ P.O.pay (x • u) f = c

def Promising (b : Bid) : Prop :=
  ∃ (v : a.hill.Row) (b' : Bid),
    b'.Good ∧ b'.Weakens b ∧
    ∀ r > 0, ∀ Ω, (a.hill.country (plaza a P u) v r b'.c b'.γ Ω).Sunny b'.k

theorem Promising.weaken {a : Airspace s} {P : Province l} {u : S.clock.Pigment → ℝ}
    {b b' : Bid} (h : Promising a P u b) (t : b.Weakens b') :
    Promising a P u b' := by
  obtain ⟨v, b₀, p₀, w₀, good⟩ := h
  exact ⟨v, b₀, p₀, w₀.trans t, good⟩

def Wind (d : Dealer S) : Prop :=
  ∀ u, S.clock.Bold p s.q.shape.order u →
    ∀ b, d.wins p s.q.shape u s.w b → Promising a P u b

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
