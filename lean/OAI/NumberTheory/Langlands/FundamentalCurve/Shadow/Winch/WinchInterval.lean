module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.WinchSpan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
import OAI.NumberTheory.Langlands.SegmentSat

/-!
# Supplying hoist requests from rational cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
open ArithmeticIntersections Arith Transverse
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C]


def aboard (A : R.Bundle) : R.StrictCat := A

variable {A B : R.Bundle} {U : A.Cut}

def take (h : A.Rational U) :
    Mor (aboard h.subbundle) (aboard A) :=
  ⟨U.incl, by
    obtain ⟨f,g,k,-⟩ := h.ses
    change Bundle.Strict _ _ _
    rw [← k]
    exact Bundle.strict_map ..⟩

def drop (h : A.Rational U) :
    Mor (aboard A) (aboard h.quotBundle) :=
  ⟨U.proj, by
    obtain ⟨f,g,-,k,-⟩ := h.ses
    change Bundle.Strict _ _ _
    rw [← k]
    exact Bundle.strict_map ..⟩

theorem edges (h : A.Rational U) : In (take h) ∧ Out (drop h) := by
  obtain ⟨f,g,e,k,s⟩ := h.ses
  constructor <;> intro x <;> erw [PointFunctor.specFun_map]
  · change (x.rep.specArrow h.subbundle A U.incl).Monic
    rw [x.rep.specStructural f e]
    exact (x.rep.short s).monic
  · change (x.rep.specArrow A h.quotBundle U.proj).Epic
    rw [x.rep.specStructural g k]
    exact (x.rep.short s).epic


theorem board (h : A.form.Interval B.form) :
    ∃ (X : R.StrictCat) (i : Mor X (aboard A)) (p : Mor X (aboard B)), In i ∧ Out p := by
  obtain ⟨q,h⟩ := h
  have k : A.Rational q.hi :=
    A.d_ne_bot.mp (by rw [← Bundle.d_form]; exact h.hi)
  have e : k.subbundle.form.Segment B.form (.epi q.proj q.proj_epic) :=
    k.segment_incl.seq_iff.mp (by rw [Sq.mono_seq_epi, q.span_proj]; exact h)
  obtain ⟨g,-,hg⟩ := (Bundle.segment_epi_iff ..).mp e
  refine ⟨_,take k,⟨_,Bundle.strict_map k.subbundle B g⟩,(edges k).1,?_⟩
  intro x
  erw [PointFunctor.specFun_map]
  change (x.rep.specArrow k.subbundle B (k.subbundle.map B g)).Epic
  rw [PointFunctor.specMap]
  exact x.rep.rightExact.map_epic hg

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
