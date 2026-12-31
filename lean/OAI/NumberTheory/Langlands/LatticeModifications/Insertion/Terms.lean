module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Pays

/-!
# Terms of payment
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [SemTensor C]
    {X : C} {Z : Type*}

/-- Offer a menu of terms to a population of sites. The choice at
each site is a pair of fees. We express them in units of `v`
(e.g. 1 or the width unit). `W` is the physical window width,
`earn` and `tol` the absolute earned mass and error length. -/
def Terms (worker : Z → Sb X) (v W earn tol : ℝ)
    (claim : Z → ℝ → ℝ → Prop) : Prop :=
  ∀ (s : Finset Z) (l u : s → ℝ), (∀ x, claim x.val (l x) (u x)) →
    Rates.Pays W (fun x : s => worker x) earn (fun x => v * l x) (fun x => v * u x) tol

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
