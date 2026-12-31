module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatCoord
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Arrays

Predicate systems over `Mat` give the arrays of P1 stabilization:rank.
Cylinders and rectangles exist intrinsically on the product array:
columns lie in one predicate, rows in another. No tensor product is
needed to define them. When ranks multiply, this notion of rectangle will
have good tensor-like properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections.Packet

namespace RawPP

variable (S : RawPP Mat) {a b : Mat}

/-- Every column lies in `p`. -/
def cols (b : Mat) (p : S.pred a) : S.pred (Mat.prod a b) :=
  Finset.univ.inf fun j : Idx b => S.pre (Mat.col j) p

/-- Every row lies in `q`. -/
def rows (a : Mat) (q : S.pred b) : S.pred (Mat.prod a b) :=
  Finset.univ.inf fun i : Idx a => S.pre (Mat.row i) q

/-- Rectangle, intersection of cylinders. -/
def rect (p : S.pred a) (q : S.pred b) : S.pred (Mat.prod a b) :=
  S.cols b p ⊓ S.rows a q

/-- Co-rectangle, sum of cylinders. -/
def corect (p : S.pred a) (q : S.pred b) : S.pred (Mat.prod a b) :=
  S.cols b p ⊔ S.rows a q

end RawPP

namespace ArithmeticIntersections.Packet

/-- Array system with unit length for the one-coordinate ambient. -/
structure UnitPP (R : Type) [CommRing R] [LinearOrder R] extends RankPP Mat R where
  len_one : len (⊤ : pred Mat.one) = 1

variable {R : Type} [CommRing R] [LinearOrder R]

instance : CoeOut (UnitPP R) (RankPP Mat R) := ⟨UnitPP.toRankPP⟩

end ArithmeticIntersections.Packet

end OAI.NumberTheory.Langlands
