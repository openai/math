module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# An interface to metric laws for centered points

For constructing entropy geometries on centered points. Intended as a
small façade to metric theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

universe u

structure CenterLaws {C : Ac} [Tensor C] [Rows C] (S : LMS C) : Prop where
  dist_act {A B} (e : Row.Iso A B) (x y : S A) :
    dist (S.act e x) (S.act e y) = dist x y
  dist_mul_sq {A B} {x x' : S A} {y y' : S B} :
    S.Centered x → S.Centered x' → S.Centered y → S.Centered y' →
    dist (S.mul x y) (S.mul x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2
  zero {A} : S.Centered (0 : S A)
  act {A B} (e : Row.Iso A B) {x : S A} : S.Centered x → S.Centered (S.act e x)
  mul {A B} {x : S A} {y : S B} : S.Centered x → S.Centered y → S.Centered (S.mul x y)
  closed (A) : IsClosed {x : S A | S.Centered x}
  convex (A) : GeoConvex {x : S A | S.Centered x}
  dilate [S.Cone] {A} {x : S A} (t : ℝ) : S.Centered x → S.Centered (Langlands.dilate t x)

class CenterAPI : Prop where
  cen {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C) : CenterLaws S

export CenterAPI (cen)

end OAI.NumberTheory.Langlands.LMS
