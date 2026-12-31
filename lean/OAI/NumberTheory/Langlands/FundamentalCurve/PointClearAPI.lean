module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.AF.Generates
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Clarity on generators gives a universal specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- Specialization to the given wire target, with factorization
property for all representatives of the point. -/
structure UniversalSpec {R : Arith} {H : Ac} [Abel H] [Tensor H] [Measured H]
    (i : TFun H R.C) (x : Point R) where
  F : TFun R.C H
  rightExact : F.toAF.RightExact
  len_eq (Y) : len H (F Y) = x Y
  id : TI (i.seq F) (TFun.id H)
  factor (P : PointFunctor R) (h : P.point = x) :
    ∃! e : TI (F.seq (i.seq P.F)) P.F,
      ∀ X, (e.app (i X)).hom = P.F.map (i.map (id.app X).hom)

/-- Target conditions, including closure under clear cuts. -/
structure ClearTarget {R : Arith} {H : Ac} [Abel H] [Tensor H] [Measured H]
    (i : TFun H R.B) : Prop where
  exact : (i.seq R.objT).toAF.Exact
  rank (X) : (i.bundle X).rank = len H X
  closed (X) (p) : (i.bundle X).Clear p →
    ∃ U : Sb X, (i.seq R.genT).toAF.sub U = p


class ClearAPI : Prop where
  universal {R : Arith} {W H : Ac.{0}} [Tensor W] [Abel H] [Tensor H] [Measured H]
      (i : TFun H R.B) (w : TFun W H) (F : AF W R.B)
      (θ : ∀ X, IsoA (i (w X)) (F X))
      (x : Point R)
      (target : ClearTarget i)
      (dense : w.toAF.SubquotDense)
      (gen : F.FormGenerates false)
      (clear : ∀ X, x.ClearAt (F.bundle X)) :
    Nonempty (UniversalSpec (i.seq R.objT) x)

end OAI.NumberTheory.Langlands.FundamentalCurve
