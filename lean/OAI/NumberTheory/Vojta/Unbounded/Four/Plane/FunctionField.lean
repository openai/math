module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Function field of a plane curve
-/

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve

variable (s : Curve)

@[expose] def ideal : Ideal Poly := Ideal.span {s.poly}

instance : s.ideal.IsPrime := by
  let _ : IsPrincipalIdealRing K := DivisionSemiring.isPrincipalIdealRing K
  exact (Ideal.span_singleton_prime s.valid.irr.ne_zero).mpr s.valid.irr.prime

abbrev CoordRing := Poly ⧸ s.ideal

/-- Fraction field of the coordinate ring. -/
def Fn := FractionRing s.CoordRing

/-- Field structure on the fraction ring of the plane coordinate ring. -/
abbrev coordinateFractionField : Field (FractionRing s.CoordRing) :=
  inferInstance

@[no_expose] instance : Field s.Fn := s.coordinateFractionField
@[no_expose] instance : Algebra K s.Fn := by
  change Algebra K (FractionRing s.CoordRing)
  infer_instance
@[no_expose] instance : Algebra s.CoordRing s.Fn := by
  change Algebra s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsScalarTower K s.CoordRing s.Fn := by
  change IsScalarTower K s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsFractionRing s.CoordRing s.Fn := by
  change IsFractionRing s.CoordRing (FractionRing s.CoordRing)
  infer_instance

/-- Coordinate functions of affine chart. -/
@[expose] def χ (i : Fin 2) : s.Fn :=
  algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk _ (MvPolynomial.X i))

/-- Four coordinate functions. -/
@[expose] def f : Fin 4 → s.Fn := coords s.χ

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
