module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places

/-!
# Low genus classification: interface

Used both in the necessity proof for C and in proving correctness of the curve test.
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

/-- Weierstrass coordinates for a chosen origin. -/
structure CubicChart (O : Place F) where
  a : K
  b : K
  smooth : 4 * a^3 + 27 * b^2 ≠ 0
  x : F
  y : F
  equation : y^2 = x^3 + algebraMap K F a * x + algebraMap K F b
  poles_x : poles x = Finsupp.single O 2
  poles_y : poles y = Finsupp.single O 3

/-- Additional data and properties: generation, lifting affine points, and
the involution (opposite) and its relation to fibers of the x-coordinate. -/
structure CubicData (O : Place F) extends CubicChart O where
  generate : K⟮x, y⟯ = ⊤
  lift (u v : K) (h : v^2 = u^3 + a*u + b) :
    ∃ P : Place F, P ≠ O ∧ P.res x = u ∧ P.res y = v
  σ : F ≃ₐ[K] F
  σx : σ x = x
  σy : σ y = -y
  σ_involutive : Function.Involutive σ
  div_x (P P' : Place F) (h : P ≠ O) (h' : ∀ z, P'.ord z = P.ord (σ z)) :
    divs (x - algebraMap K F (P.res x)) =
      Finsupp.single P 1 + Finsupp.single P' 1 - Finsupp.single O 2

/-- Classification, output statement for use by other components. -/
class Classification : Prop where
  line {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 0) (O : Place F) :
    ∃ x : F, poles x = Finsupp.single O 1
  cubic {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 1) (O : Place F) :
    Nonempty (CubicData O)

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
