module
public import OAI.NumberTheory.Langlands.Ribbon.Arith
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong

/-! # Strong maps preserve valid ribbons -/

public section
namespace OAI.NumberTheory.Langlands.Ribbon
open ArithmeticIntersections Arith

variable {R S : Arith}

private theorem map_neutral {m : Map R S} (hm : m.Strong) {A : R.Bundle} (ha : A.Neutral) :
    (m.bundle A).Neutral := by
  refine ⟨(m.deg_eq A.obj).trans ha.deg, ?_⟩
  have h := hm A [] 0
  simp [Bundle.tiltSup] at h
  intro X
  exact (le_iSup _ X).trans (h.le.trans (iSup_le ha.nonpos))

theorem Valid.push {I : Ribbon R.B} (h : I.Valid) {m : Map R S}
    (hm : m.Strong) : (I.push m.bundleT).Valid where
  neutral e := map_neutral hm (h.neutral e)
  rank e := (m.rank_eq (I.bun e).gen).trans (h.rank e)
