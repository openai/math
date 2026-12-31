module

public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-!
# Transport of interval presentations
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

public noncomputable section

open ArithmeticIntersections Arith

section

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {H : S.ArithModel}
  {M : T.ArithModel} (m : BasedTMap H.F M.F)
  {W : C} {X : H.R.G} (p : Sq (H.bundle W).gen X)

@[expose]
def transport : Sq (M.bundle W).gen (m.g X) :=
  let i := (m.giso W).symm
  (Sq.epi i.hom i.hom_epic).seq (m.exactG.sq p)

theorem transport_lo : (transport m p).lo = m.cut p.lo := by
  rw [BasedAddMap.cut, IsoA.push_eq_pull]
  simp only [transport, Sq.seq_lo, Sq.epi_pull, AF.Exact.sq_lo]
  rfl

theorem transport_hi : (transport m p).hi = m.cut p.hi := by
  rw [BasedAddMap.cut, IsoA.push_eq_pull]
  simp only [transport, Sq.seq_hi, Sq.epi_pull, AF.Exact.sq_hi]
  rfl

theorem transport_segment {A : H.R.Bundle} {q : Sq (H.bundle W).gen A.gen}
    (h : (H.bundle W).form.Segment A.form q) :
    (M.bundle W).form.Segment (m.bundle A).form (transport m q) := by
  have s := m.segment h
  rw [AddMap.form_bundle, AddMap.form_bundle] at s
  refine Form.Segment.seq ((Form.segment_iso _).mpr ?_) s
  rw [← m.reframe_giso W, ← Form.reframe_trans]
  simp

end

namespace Resolution

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {close : Bool} {W : C}

variable {X : H.R.G} (p : Sq (H.bundle W).gen X)

@[expose]
def ambient : Sq (M.bundle W).gen (H.realize.g X) :=
  transport H.realize.toBasedTMap p

theorem ambient_lo : (ambient p).lo = H.realize.cut p.lo :=
  transport_lo H.realize.toBasedTMap p

theorem ambient_hi : (ambient p).hi = H.realize.cut p.hi :=
  transport_hi H.realize.toBasedTMap p

theorem ambient_segment {A : H.R.Bundle} {q : Sq (H.bundle W).gen A.gen}
    (h : (H.bundle W).form.Segment A.form q) :
    (M.bundle W).form.Segment (H.realize.bundle A).form (ambient q) :=
  transport_segment H.realize.toBasedTMap h

end Resolution

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel
