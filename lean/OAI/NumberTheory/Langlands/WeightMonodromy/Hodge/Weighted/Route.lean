module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Pier
public import OAI.NumberTheory.Langlands.LFieldVisible

/-!
# Channel criterion

To get a Pier on a pair of fields it is enough to have ramification
outside a fixed finite set excluded, degree mildly bounded, and enough
ramification at p for thinning. This criterion isolates the sparse
construction (which uses no row system).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

def light (p : ℕ) [Fact p.Prime] (K : GField) : FinPlace K :=
  K.visible (localPlace p)

structure Dock (p : ℕ) [Fact p.Prime] (K₀ : GField) (bad : Finset Nat.Primes)
    (m : ℕ) (K : GField) : Prop where
  le : K₀ ≤ K
  unram (q : Nat.Primes) : q ∉ bad → (FinPlace.ratEquiv.symm q).Unram K
  degree : K.d ≤ p ^ (m ^ 3)
  depth : p ^ (4*m) ∣ (light p K).relE le

def Channel [EN.Env] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K₀ : GField) (bad : Finset Nat.Primes),
    ∃ L D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, ∀ K, Dock p K₀ bad m K → HasPier p K₀ K ε L D δ m

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
