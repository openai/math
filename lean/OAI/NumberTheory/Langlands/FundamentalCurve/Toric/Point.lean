module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Criterion
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Output of extraction for §15

An algebraic number x with distinct sizes at r, and a strict majority
fixed by Frobenius on the given split-prime set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Filter _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

/-- Sufficient supply of split primes for extraction (finite deletions allowed). -/
def Plentiful (σ : Set Nat.Primes) : Prop :=
  ∀ S : Set Nat.Primes, (∀ᶠ q in cofinite, q ∈ σ → q ∈ S) →
    ∀ M : ℝ, ∃ P : Finset Nat.Primes, ↑P ⊆ S ∧ M ≤ ∑ q ∈ P, Real.log q.val / q.val

/-- Number of distinct sizes of x at r. -/
def sizes (K : GField) (x : K) (r : Nat.Primes) : ℕ :=
  Set.ncard (Set.range fun v : AbovePrime K r => v.1.toPlace.abv x)

def Point (m : ℕ) (r : Nat.Primes) (σ : Set Nat.Primes) : Prop :=
  ∃ (K : GField) (x : K), m ≤ sizes K x r ∧ m ≤ Nat.card (conjugates (K.emb x)) ∧
    ∀ᶠ q in cofinite, q ∈ σ →
      ∀ (v : AbovePrime K q) (g : AbsGal ℚ), K.proj g = v.1.arFrob ℚ →
        (0.98 : ℝ) * Nat.card (conjugates (K.emb x)) ≤
          Nat.card {y : conjugates (K.emb x) // g • y = y}

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
