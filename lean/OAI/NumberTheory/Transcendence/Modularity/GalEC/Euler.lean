module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Backing: conventional Euler recipe

To make explicit why Mathlib LFunction implements the recipe, in
particular why the choices of minimal model in its definition are
harmless. Use local models directly over ℤ_[p].

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve

/-- Local recipe for the sequence b(n)=a(p^n). -/
def Matches (p : ℕ) [Fact p.Prime] (M : WeierstrassCurve ℚ_[p])
    [M.IsMinimal ℤ_[p]] (b : ℕ → ℤ) : Prop :=
  (M.HasGoodReduction ℤ_[p] →
    b 1 = p+1 - Nat.card (M.reduction ℤ_[p]).toAffine.Point ∧
    ∀ n, b (n+2) = b 1 * b (n+1) - p * b n) ∧
  (M.HasSplitMultiplicativeReduction ℤ_[p] → ∀ n, b (n+1) = 1) ∧
  (M.HasMultiplicativeReduction ℤ_[p] → ¬M.HasSplitMultiplicativeReduction ℤ_[p] →
    ∀ n, b (n+1) = -b n) ∧
  (M.HasAdditiveReduction ℤ_[p] → ∀ n, b (n+1) = 0)

def EulerRecipe : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    E.LFunction.IsMultiplicative ∧
    ∀ (p : ℕ) [Fact p.Prime] (M : WeierstrassCurve ℚ_[p]) [M.IsMinimal ℤ_[p]],
      (∃ v : VariableChange ℚ_[p], v • E.baseChange ℚ_[p] = M) →
      Matches p M (fun n => E.LFunction (p ^ n))

end OAI.NumberTheory.Transcendence.Modularity.EC
