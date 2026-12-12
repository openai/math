module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Algebraic input for curves

A smooth affine curve over a field specified by its affine algebra. We do
not impose connectedness. Smooth means smooth of finite presentation; the
cotangent rank is required to be 1 at every point (relative dimension 1).

`HdR` is affine first de Rham cohomology on such a curve, using the concrete
description (global differentials modulo exact differentials).
-/

@[expose] public section
noncomputable section

open KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.Curves

/-- `A` presents a smooth affine curve over `k`. -/
class SmoothCurve (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop
    extends Algebra.Smooth k A where
  rankAtStalk : Module.rankAtStalk (R := A) Ω[A⁄k] = 1

/-- First de Rham cohomology (curve case). This formula is only intended to
compute de Rham cohomology on smooth affine curves: all forms are closed.
-/
abbrev HdR (k A : Type*) [Field k] [CommRing A] [Algebra k A] :=
  Ω[A⁄k] ⧸ LinearMap.range (D k A).toLinearMap

/-- Class of a regular form. -/
abbrev classOf (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Ω[A⁄k] →ₗ[k] HdR k A :=
  Submodule.mkQ _

end OAI.NumberTheory.Transcendence.Curves
