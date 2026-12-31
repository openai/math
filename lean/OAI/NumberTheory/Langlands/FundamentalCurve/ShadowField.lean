module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Proposition fc:stack:field -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Cardinal

class HaveManyScalars : Prop where
  many (B : Base) [B.Valid] : 𝔠 ≤ #B.R.k

class HaveScalarClosure : Prop where
  closed (B : Base) [B.Valid] : IsAlgClosed B.R.k

instance (B : Base) [B.Valid] [HaveManyScalars] : Uncountable B.R.k :=
  aleph0_lt_mk_iff.mp (aleph0_lt_continuum.trans_le (HaveManyScalars.many B))

attribute [instance] HaveScalarClosure.closed
