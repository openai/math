module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Precursor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Output
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime

/-!
# Residue table theorem API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Chamber ArithmeticIntersections

variable {R : Type} [CommRing R] [Finite R]

def Loads (t : Terrain) (r : ℕ) (c : Nat.Primes → ℤ → R) (k : ℕ) : Prop :=
  ∃ (B : Base) (_ : B.R.Full) (L : ℝ) (T : ETape B.P L),
    B.Valid ∧ 2 * t.L ≤ L ∧ T.Valid ∧ T.mult = 1 ∧
    ∃ (I : Type) (U : UFrame I) (b : Rig U R (Pen k))
      (X : Precursor t T b), X.Laws r c

/-- Precursors with arbitrarily many axes. -/
def Loadable (t : Terrain) (r : ℕ) (c : Nat.Primes → ℤ → R) : Prop :=
  ∀ n, ∃ k ≥ n, Loads t r c k

/-- From chamber voices to analytic residue interpolation. -/
class TableAPI : Prop where
  table {R : Type} [CommRing R] [Finite R] [Nontrivial R] {t : Terrain} {r : ℕ}
    {c : Nat.Primes → ℤ → R}
    (period : ∀ p ∈ t.good, ∀ j, c p (j+t.N) = c p j)
    (even : ∀ p ∈ t.good, ∀ j, c p (-j) = c p j)
    (diag : ∃ d, ∀ p ∈ t.good, c p 0 = d)
    (load : Loadable t r c) : TableLift t.good r c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
