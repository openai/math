module

public import OAI.NumberTheory.Langlands.OrbitsScene
public import OAI.NumberTheory.Langlands.Profile.Crossing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic

/-! Transfer to ambient records. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith
open scoped ENNReal

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}
    (h : OrbitScene l m)
    {w : ℝ} {A C : Profile G} (ok : l.BraidOK w 0 A C)
    {M} (r : l.Record w A C M)
    {v : B.R.Place}

theorem crossing_test (hd : Disjoint (tsupport A) (tsupport C)) : (A.crossing C).ContactTest :=
  ⟨A.continuous_crossing _, A.one_notMem_tsupport_interaction C hd⟩

include h ok r

theorem record_size {a} (ha : IsBoundedSize a) :
    a M = t.mult * a (m.contactIdeal (A.interaction C)).quot := by
  have := r.isTorsion (h.sup_kernel ok)
  exact (ha.iso (r.iso.some.trans (h.braid_record ok).iso.some.symm)).trans
    (h.braid.size ha ok)

variable [TraceKit B.R] (hf : m.FiniteDepth v)
    (hd : Disjoint (tsupport A) (tsupport C)) (e : v.Eval)
include hf hd

theorem record_loss :
    e.loss M = ENNReal.ofReal t.mult * m.contactDepth e (A.interaction C) := by
  refine Eq.trans ?_ (h.braid.loss e hf ok hd)
  unfold Place.Eval.loss
  simp_rw [e.trace_iso (r.iso.some.trans (h.braid_record ok).iso.some.symm)]

theorem record_finite : e.loss M < ∞ := by
  rw [h.record_loss ok r hf hd]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf e (A.crossing C) (crossing_test hd))

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
