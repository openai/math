module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Smog

/-!
# Analytic independence cost for pruning cuts
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open Real
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  (D : Vox A p C)

/-- Dependence cost on windows, including after saturation of
individual pruning cuts. No count condition needed. -/
def SparseGrade : Prop :=
  ∀ {L : Lab K} (m : Micro) (n : Net D.geo L) {E H a : ℝ},
    0 ≤ H → 0 ≤ a →
    (∀ i, (n.ray i).energy m = E) →
    n.Sparse m E a →
    (∑ i, rk (genRed H (pruning D (n.ray i) E (n.loss i)))) -
        rk (forest D H E n)
      ≤ H * ((Fintype.card n.Idx : ℝ) ^ 2 *
        exp (-workerClock m * (E/2+a)))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
