module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.SeatBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! # Seat change equations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}
  {S : Arith} {G : TFun W S.B}
  (s : Seat F) (t : Seat G) (m : BasedTMap F G)

namespace Change

/-- Wire comparison required in any change. -/
def matchIso : TI (s.wire.seq (s.i.seq m.cT)) (t.wire.seq t.i) :=
  ((s.ci.post m.cT).trans (m.cTI.trans t.ci.symm)).copyEnds (TFun.seq_assoc ..) rfl

theorem matchIso_hom (X) :
    ((matchIso s t m).app X).hom =
    m.c.map (s.ciso X).hom ≫ₐ (m.ciso X).hom ≫ₐ (t.ciso X).inv := rfl

variable {s t m}

/-- Transport integral horizontal subobjects. -/
theorem i_sub (e : Change s t m) (hs : s.Good) {U} (u : Sb U) :
    t.i.sub (e.f.sub u) =
    (e.over.app U).hom.push (m.c.sub (s.i.sub u)) := by
  rw [← e.scales.exact.seq_sub, ← hs.exact.seq_sub]
  exact (e.over.push_sub u).symm

theorem sub_send (e : Change s t m) (hs : s.Good) (ht : t.Good)
    {X} (u : Sb (s.wire X)) :
    t.sub (e.send u) = m.sub (s.sub u) := by
  rw [sub, send, BasedAddMap.sub, sub, ht.exact.sub_push, e.i_sub hs, m.exactC.sub_push,
    ← Mor.seq_push (f := t.i.map _), ← Mor.seq_push, e.comm, Mor.seq_push]

theorem cut_send (e : Change s t m) (hs : s.Good) (ht : t.Good)
    {X} (u : Sb (s.wire X)) :
    t.cut (e.send u) = m.cut (s.cut u) := by
  rw [← t.fiber_sub, e.sub_send hs ht, BasedAddMap.sub, (m.bundle _).fiber_push, m.fiber_sub,
    s.fiber_sub]
  rfl

variable [Abel W] [Measured W] [TensorMeasured W] (t m)

/-- Out of the native seat, any based map yields tautological change. -/
def ofNative (h : t.wire.Scales 1) : Change (native F) t m where
  f := t.wire
  scales := h
  over := m.cTI.trans t.ci.symm
  iso := (TI.refl t.wire).copyEnds (TFun.id_seq _).symm rfl
  comm X := by
    change ((m.ciso X).hom ≫ₐ (t.ciso X).inv) ≫ₐ
      t.i.map (aid _) ≫ₐ (t.ciso X).hom = m.c.map (aid _) ≫ₐ _
    simp

end Change
end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
