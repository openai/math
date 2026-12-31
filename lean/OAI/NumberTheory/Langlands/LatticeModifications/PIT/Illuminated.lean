module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RaiseKit

/-!
Illumination principle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Gild at fixed width and fixed marker per term.
Aggregate scale bounded. -/
def Illuminated (s : Station I) {a b} (f : Tape M a b) :=
  ∃ c : ℝ, ∀ᶠ i in s.U.f,
    ∃ (J : Type) (_ : Fintype J) (Y Z D : J → Tokens) (m : J → Marker)
      (X : J → M.N i) (l : Dial M i (a i) Y X) (r : Dial M i (b i) Z X)
      (v : ∀ j, EntryCoin M i (D j)),
      l.Ink r v (f.val i) ∧
      (∀ j, Mint M i (D j) (v j) ∧ (Y j).width = (Z j).width ∧
        (s.K i).Marked (Y j) (m j) ∧ (s.K i).Marked (Z j) (m j) ∧
        (m j).slots = s.F.slots ∧ s.Gate (m j)) ∧
      ∑ j, (M.bench i).rank (X j) * (s.s i).unit (m j) ≤ c

class Illumination : Prop where
  gild {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {B : Kite.Provider M}
      {a b} {f : Tape M a b} {x} :
    Anchor s p B → Swarm s x a → Swarm s x b → Illuminated s f →
      f.Neutral s p ∧ ∀ P : Plate p, Protected s B x P → f.Fills s P P

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
