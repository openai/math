module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.PseudoeffectiveCone
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.NumberTheory.Vojta.Geometry.Numerical.ChernClasses
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

open AlgebraicGeometry CategoryTheory

theorem nOne_finite {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] : FiniteDimensional ℝ (NOne X) :=
  NumericalDimension.finite_aux π fun C => Numerical.degree_spec C.π

end OAI.NumberTheory.Vojta.Geometry
