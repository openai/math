module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Criterion to build a seat -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}

/-- To prove good, enough show fullness, faithfulness, exactness,
and surjectivity on degree-zero subobjects, for the coherent functor;
scales on generic. -/
theorem good_of_i (s : Seat F)
    (dense : s.wire.SubquotDense)
    (neutral : ∀ X, (s.emb.bundle X).Neutral)
    (exact : s.i.Exact) (faithful : s.i.Faithful) (full : s.i.Full)
    (scales : s.g.Scales 1)
    (closed : ∀ X (u : Sb (s.i X)), R.deg u.obj = 0 → ∃ x, s.i.sub x = u) :
    s.Good where
  dense := dense
  neutral := neutral
  exact := exact
  faithful := faithful
  full := full
  scales := scales
  closed {X} b hb := by
    let A := s.emb.bundle X
    have h : A.Rational b := Bundle.d_ne_bot.mp (by
      rw [show A.d b = 0 from hb, ← EReal.coe_zero]
      exact (EReal.bot_lt_coe 0).ne')
    obtain ⟨x, hx⟩ := closed X (A.sat b)
      (EReal.coe_injective (h.d_eq.symm.trans (hb.trans EReal.coe_zero.symm)))
    refine ⟨x, ?_⟩
    calc
      _ = A.fiber (s.i.sub x) := ((s.emb.bundle _).fiber_range A _).symm
      _ = b := by rw [hx, h.fiber_sat]

/-- Degree-zero cuts on neutrals always lift to the neutral category. -/
theorem exists_nObj_sub {X : R.N} (u : Sb (R.nObj X)) (hu : R.deg u.obj = 0) :
    ∃ x, R.nObj.sub x = u := by
  let Y := ((R.neutral_ofN X).obj.sub u hu).inN
  let f : Mor Y X := u.incl
  exact ⟨f.range, (R.exact_nObj.sub_range f).trans u.range_incl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
