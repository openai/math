module

public import OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Data.Fin.VecNotation

/-!
# Four-term plane curves

We work on the affine chart `[1:x:y:-1-x-y]`, which contains the boundary
complement. The irreducible projective curves not contained in the boundary
are thus specified by irreducible bivariate polynomials whose loci meet the
boundary complement (take the projective closure). We normalize leading
coefficient lex to one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

abbrev Poly := MvPolynomial (Fin 2) K

def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]

def U (x : Fin 2 → K) : Prop :=
  ∀ i, coords x i ≠ 0

def locus (p : Poly) : Set (Fin 2 → K) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}

structure PlaneCurve (p : Poly) : Prop where
  irr : Irreducible p
  monic : MonomialOrder.lex.leadingCoeff p = 1
  meets : (locus p).Nonempty

/-- Curves encoded as above. -/
@[ext] structure Curve where
  poly : Poly
  valid : PlaneCurve poly

/-- Plane degree. -/
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree

end OAI.NumberTheory.Vojta.Unbounded.Four
