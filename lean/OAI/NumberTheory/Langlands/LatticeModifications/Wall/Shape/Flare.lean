module

public import Mathlib.Data.Pi.Interval

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Cape

/-!
# Flare

Data associating a toll-pricing game with a mosaic center decorated by
an auxiliary marker graph.

`maker` for the desired vector creation; `seer` for the vector tracing;
`scale` trace period multiplier.

`graphCoeff` specifies the class of the graph on the ordinary bare center
in the signed variables. We store it in coefficient format (indexed by monomials
in auxiliary variables), only using the values on a finite box.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster}

structure Flare (S : Shape R) extends Brocade S where
  base : S.Center
  m : ℕ
  pos : 0 < m
  dim : S.dim = 2 * m
  maker : Regalia S.Panel
  seer : Regalia S.Panel
  graphCoeff : (base.profile.Aux → ℕ) → MvPolynomial base.profile.Leg ℚ
  scale : ℚ

variable {S : Shape R}

def Flare.graph (f : S.Flare) : MvPolynomial S.Panel ℚ :=
  ∑ e ∈ Finset.Iic f.base.profile.dim, f.base.tensor (f.graphCoeff e) e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
