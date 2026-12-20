module

public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North Filter
open scoped Matrix

/-- Existence of a quadratic twist of a global integral representation
satisfying our mildness convention everywhere away from p. -/
class Twist : Prop where
  find {p : Nat.Primes} (hp : 3 ≤ p.val) (V : GRep p) (hu : ∀ᶠ q in cofinite, V.Ur q) :
    ∃ (W : GRep p) (d : ℚ), d ≠ 0 ∧ W.Mild ∧ (V.Adequate → W.Adequate) ∧
      ∀ z : QB, z ^ 2 = d → ∀ g : GQ,
        (g z = z → W.rho g = V.rho g) ∧
        (g z = -z → W.rho g = -V.rho g)
