module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Span

/-!
# Low projection equipment

A convenient ABI isolating the strict transverse projections needed
for score transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

open Filter

/-- A projection after installing battery W that remains strictly monic on
all (amplified) strict subobjects up to a threshold. -/
def ClearUpTo {X W Y : FB C} (p : Mor (X ⊗ₒ W) Y) (a : ℝ) :=
  ∀ {U} {f : Mor U X}, f.StrictMono → area U ≤ a → (f ▷ₐ W ≫ₐ p).StrictMono

structure Equipment (J : TFun N (FB C)) where
  supply (a : ℝ) : 0 ≤ a → ∃ X, Wired J X ∧ area X = a
  fresh : Filter (FB C)
  ne : fresh.NeBot
  good : ∀ᶠ W in fresh, Wired J W ∧ area W = 1
  project {X : FB C} : Wired J X → ∀ a : ℝ, 0 ≤ a →
    ∀ᶠ W in fresh, ∃ Y, ∃ (p : Mor (X ⊗ₒ W) Y), area Y = a ∧ ClearUpTo p a

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
