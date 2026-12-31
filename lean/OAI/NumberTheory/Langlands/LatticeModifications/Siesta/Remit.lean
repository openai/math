module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Turning step token bills into badge cubes

In the singleton-sibling application a full tray is used. Allow charging
bills on a larger badge shelf than our tray's.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Siesta

open Supply Vacuum

/-- Coherent physical realization of plain words.
Year-local predicates; no purity across cars for charges or rows. -/
structure Remit (T : Tray) (F : Face) (S : Shelf) (pay : Tokens → Badges) : Prop where
  sub {A : Tokens} : A ⊆ T.kit.tokens → A.Plain → pay A ⊆ S.inventory
  cat {A B C : Tokens} :
    CatWords A B C → C ⊆ T.kit.tokens → C.Plain → CatWords (pay A) (pay B) (pay C)
  lags {A Y : Tokens} {M : Marker} :
    A ⊆ T.kit.tokens → A.Plain → A.Fits F → T.kit.Marked A M → M.slots = F.slots →
    Y ⊆ T.kit.tokens → Y.Steps → Y.Fits F → T.kit.Before Y M.word →
    S.Lags (pay Y) (pay A)
  stretch (k : ℕ) : ∃ v : ℚ, 0 < v ∧ ∀ Y : Tokens,
    Y ⊆ T.kit.tokens → Y.Steps → (∀ t ∈ Y, t.addr.lane = k) →
    (pay Y).width = v • Y.width

def Rated (T : Tray) (F : Face) (pay : Tokens → Badges)
    (s : Scale) (r : RateCard) : Prop :=
  ∀ (A : Tokens) M,
    A ⊆ T.kit.tokens → A.Plain → A.Fits F → T.kit.Marked A M → M.slots = F.slots →
    r.unit (pay A) = s.unit M


structure Stamped (T : Tray) (pay : Tokens → Badges)
    {N : Ac.{0}} [Tensor N] (b : Book N Badge) (R : Graded N (Token → ℤ)) : Prop where
  page {A : Tokens} : A ⊆ T.kit.tokens → A.Plain → R.book.v A = b.v (pay A)
  book_mul {A B C : Tokens} :
    CatWords A B C → C ⊆ T.kit.tokens → C.Plain →
    ArrowEq (R.book.mul A B C) (b.mul (pay A) (pay B) (pay C))

