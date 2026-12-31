module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Band
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.TestSingle
public import OAI.ArithmeticGeometry.Langlands.Word.Defs
public import OAI.Combinatorics.Langlands.LogSize

public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Receipts

Word lifts with small carries for coefficients at Frobenius, on two
bands of primes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Real _root_.Filter

/-- Geometric-grid location of a band. -/
def start (p z : ℕ) : ℝ := (p : ℝ) ^ (100 * z)

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Representatives for prefixes. -/
structure Slip (b k : ℕ) where
  le : k ≤ b
  put : Word K k → Word K b
  put_zero : put 0 = 0
  back (u) : Word.reduce le (put u) = u

variable {K} {b k l : ℕ} (x : Slip K b k) (y : Slip K b l)

/-- Carry discrepancies constrained to vanish to depth l. -/
def Slip.carries (m : integers K) : Set (Word K b) :=
  {w | Word.reduce y.le w = 0 ∧ ∃ u u' v v',
    w = Word.mk b m * (x.put u - x.put u') - (y.put v - y.put v')}

def Slip.cost (m : integers K) : ℝ :=
  logSize (x.carries y m)

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)

def coeff (g : AbsGal ℚ) : integers c.K := ⟨c.R.coeff g, c.R.norm_coeff_le _⟩

def trace (q : Nat.Primes) : integers c.K :=
  c.coeff (FinPlace.ratEquiv.symm q).aFrob

structure Receipt (s : Stage) (ε D δ : ℝ) where
  a : ℕ
  a_le : a ≤ s.m
  a_large : s.m ≤ a ^ 2
  full : s.kx = s.ky → a = s.m
  x : Slip c.K s.b s.kx
  y : Slip c.K s.b s.ky
  x_small : x.cost x 1 ≤ ε * s.b
  y_small : y.cost y 1 ≤ ε * s.b
  helper : Trim (start p a) D δ fun q => x.cost x (c.trace q) ≤ ε * s.b
  main : Trim (start p s.m) D δ fun q => x.cost y (c.trace q) ≤ ε * s.b

/-- Condition of being able to use receipts to play. -/
def Accepts (z : Store) (B : Blocks p) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, ∀ s : Stage, s.m = m →
      s.b ≤ s.m ^ 2 → s.kx + s.m ≤ s.b → c.Receipt s ε D δ → z B s ε

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
