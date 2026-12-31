module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
public import OAI.NumberTheory.Langlands.PriceDefs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Family of prices parametrized by a tube of labels

Chart `P` over label cone `L`. The complex price charge at `z ∈ L.tube`
should be the **evaluation at `-z`** of the fixed polynomial `P.χ`.
This convention is also used for the interpolated probes. Here only
the data; laws are separate assumptions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

structure Chart {ι : Type} (L : Lab ι) (C : TriCat) where
  /-- Used only in the tube. -/
  price (z : ι → ℂ) : Price C
  χ (X : C) : MvPolynomial ι ℂ

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
