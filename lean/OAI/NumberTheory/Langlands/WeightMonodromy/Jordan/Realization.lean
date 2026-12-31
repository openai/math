module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Program
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Permit

/-!
# Realizing networks

We phrase realization for two scales. For the single scale we can
simply use the same alphabet on both scales, then keep just the first
network. Note: no compatibility conditions here with any programs.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-- Raw entropy of one word is O(M). -/
def Growth (P : Pad) (M : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ j, Real.log (Nat.card (P.W j)) ≤ c * M j

def Realization (p : Permit) : Prop :=
  ∀ {d : Dial} {S : Spindle} {t u : Tape S d} {a b : Run} (k : Cord a b),
    (∀ j, p (d.n j) (k j)) →
      Growth t.pad d.n → Growth u.pad (fun j => 2 ^ d.n j) →
      ∀ r : Reduction u.pad t.pad,
        ∃ (G : Track) (X : SmallNet G t.pad a) (Y : LargeNet G u.pad b), Coupled k r X Y

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
