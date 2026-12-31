module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Charging intersection gains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- A fee pays for gains across a family of beams. Use nonnegative
weights (e.g. lens areas). -/
def Fee.Charges {S : Static} {X : Screen S} (p : Fee X)
    {ι : Type*} [Fintype ι] {Y : ι → Screen S}
    (b : ∀ i, Beam X (Y i)) (w : ι → ℝ) : Prop :=
  ∀ {A} (x y : X.Cut A),
    p.bill (x ⊔ y) + p.bill (x ⊓ y) + ↑(∑ i, w i * (b i).gain x y : ℝ) ≤ p.bill x + p.bill y

end OAI.NumberTheory.Langlands.GaloisReciprocity
