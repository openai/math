module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# The upstairs switch for quantities on sigil words

An upgrade principle for a scalar estimate on a positive ticket.
The estimate can have parameters varying per year but respects
inventory (depends only on that sigil word).

Criteria:
1. In each year separately it works in the limit of fresh singletons.
2. Invariance between *any two tickets in one room* (valid deck,
   same width). Only tested in ultrafilters mapping to the original one.

Then the estimate works at all tickets.

Meant for upgrading at unary Years: try
`cost := excess over forecast ...`
(even with width chosen per Year). Supply invariance e.g. by the
positive tester switch. Fresh rooms freeze *all* the yearly parameters,
including width; this is the point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply PIT
open scoped Topology

namespace KH

/-- Testing tier at the width. Only the gate, palette, kit, padding,
and role guard count. -/
@[instance_reducible]
def hall {J : Type} {V : UFrame J} (d : Deck V) (f : Face) (b : ℕ) : Station J where
  U := V
  K := d.kit
  s _ := default
  F := f
  trim := RoleSpare V
  batch := b

def letters (T : Tray) (A : Tokens) : Sigils := (T.base A).withZoom T.badgeZoom

abbrev Tier {J : Type} {V : UFrame J} (d : Deck V) (f : Face) (b : ℕ) :=
  OrdMark (hall d f b)

variable {I : Type} (U : UFrame I) (F f : Face) (x : Qty) (b : ℕ)
variable (fee : I → Sigils → ℝ)

/-- Fresh-room test at one year. -/
def FreshTest (i : I) : Prop :=
  ∀ {J : Type} {V : UFrame J} (d : Deck V), d.Under F → d.Covers f → d.card = 1 →
    ∀ {A m}, Tier d f b x A m →
      Tendsto (fun j => fee i (letters (d.tray j) (A j))) V.f (𝓝 0)

/-- Room switching test over the original years. -/
def HallTest : Prop :=
  ∀ {J : Type} {V : UFrame J} (d : Deck V), d.Under F → d.Covers f →
    ∀ r : J → I, Tendsto r V.f U.f →
      ∀ {A B m n}, Tier d f b x A m → Tier d f b x B n →
        Tendsto (fun j => fee (r j) (letters (d.tray j) (A j))) V.f (𝓝 0) →
        Tendsto (fun j => fee (r j) (letters (d.tray j) (B j))) V.f (𝓝 0)

/-- Upstairs principle. -/
def UpstairsLaw : Prop :=
  ∀ {I : Type} {U : UFrame I} {F f : Face} {x : Qty} {b : ℕ}
    (fee : I → Sigils → ℝ),
    f.Nonempty →
    (∀ᶠ i in U.f, FreshTest F f x b fee i) →
    HallTest U F f x b fee →
      ∀ d : Deck U, d.Under F → d.Covers f →
        ∀ {A m}, Tier d f b x A m →
          Tendsto (fun i => fee i (letters (d.tray i) (A i))) U.f (𝓝 0)

end KH
end OAI.NumberTheory.Langlands.LatticeModifications
