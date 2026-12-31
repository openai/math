module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs

/-! # Tangent specialization datum -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

def PointFunctor.watch (P : PointFunctor R) : Watch R where
  D := P.D
  F := P.F.toAF
  scale := 1
  rank_bundle X _ := (P.rank_bundle X).trans (one_mul _).symm
  rightExact := P.rightExact

namespace Point

open Classical in
/-- Tangent value at a point as an integral arrow. For neutral bundles,
point satisfying clarity, strict arrow. -/
def tan (x : Point R) (A B : R.Bundle) (f : Mor A.gen B.gen) : Mor A.obj B.obj :=
  if h : ∃ i : Mor A.obj B.obj, x.rep.watch.F.map i = x.rep.watch.sp A B f then h.choose else 0
