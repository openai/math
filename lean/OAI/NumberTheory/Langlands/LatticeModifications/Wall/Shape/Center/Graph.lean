module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeIntro
public import OAI.NumberTheory.Langlands.LatticeModifications.Cape
public import OAI.NumberTheory.Langlands.LatticeModifications.BSCourt
public import Mathlib.Data.Pi.Interval

/-!
# The class of the marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)

open MvPolynomial

/-- Coefficients indexed by auxiliary exponents; only indices inside the box are used.
These are Leg-polynomials, evaluated with signs using `lining`. -/
abbrev Ink :=
  (c.profile.Aux → ℕ) → MvPolynomial c.profile.Leg ℚ

def blended (q : c.Ink) :=
  ∑ e ∈ Finset.Iic c.profile.dim, c.tensor (q e) e

def Tint (q : c.Ink) (n : ℕ) : Prop :=
  ∀ e, e ≤ c.profile.dim → q e = 0 ∨ ∃ k, (q e).IsHomogeneous k ∧ k + ∑ i, e i = n

open AG AG.Space _root_.CategoryTheory

abbrev loft := c.profile.castSpace c.a R.k

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def panels (j : S.Panel) : A c.loft :=
  c1 (c.profile.castLine c.a R.k (c.idx.symm j))

/-- Specification of a coefficient expression for the marker.
`graph` says the polynomial in width Chern classes cuts out the actual special-fiber
marker cycle. -/
structure Spec (z : c.Quill) (q : c.Ink) : Prop where
  tint : c.Tint q z.gap
  graph :
    (flatOp (toPt c.loft)).thenAs (aeval c.panels (c.blended q)) (Category.id_comp _) =
    (flatOp (toPt (c.trim z).C)).post (c.trim z).ι rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
