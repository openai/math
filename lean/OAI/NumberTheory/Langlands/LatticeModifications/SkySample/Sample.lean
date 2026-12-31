module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.LocalExactTensor
public import OAI.NumberTheory.Langlands.FullSub.FullRestrict

/-!
# A local sample of the arithmetic

Format for concrete visits to a campus evaluation. We will be working under
the additional hypotheses of length completeness and scalarity (`Subsingleton (Eval C)`).
Nothing here commits us to any particular construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open ArithmeticIntersections Arith

variable {R : Arith} [SlopeTensor R]

structure SkySample (v : R.Place) [v.Central] (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C] where
  e : v.Eval
  F : STFun v.Tors C
  h : F.LocalTensor
  k : ∀ X, len C (F X) = e.length X

variable [NeutralTensor R] {v : R.Place} [v.Central]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]

/-- Projection of neutral objects. -/
@[instance_reducible] def SkySample.projection (S : SkySample v C) : TFun R.N (FB C) :=
  (R.nSub.restrictT v.formalT).seq S.h.fbT

end OAI.NumberTheory.Langlands.LatticeModifications
