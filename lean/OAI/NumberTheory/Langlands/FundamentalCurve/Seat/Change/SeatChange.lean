module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Seat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based

/-! # Comparing seats along a based arithmetic map -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Seat

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {W : Ac.{0}} [Tensor W] {F : TFun W R.B}
  {S : Arith} {G : TFun W S.B}
  (s : Seat F) (t : Seat G) (m : BasedTMap F G)

/-- Transport horizontal categories over coherent functor of m,
taking wires to wires with compatible comparison. -/
structure Change where
  f : TFun s.H t.H
  scales : f.Scales 1
  /-- Compare coherent inclusions. -/
  over : TI (s.i.seq m.cT) (f.seq t.i)
  /-- Compare horizontal wires. -/
  iso : TI (s.wire.seq f) t.wire
  comm (X) :
    (over.app (s.wire X)).hom ≫ₐ t.i.map (iso.app X).hom ≫ₐ (t.ciso X).hom =
    m.c.map (s.ciso X).hom ≫ₐ (m.ciso X).hom

/-- Send a horizontal subobject of a wire. -/
def Change.send {s t m} (e : Change (F := F) (G := G) s t m)
    {X : W} (u : Sb (s.wire X)) : Sb (t.wire X) :=
  (e.iso.app X).hom.push (e.f.sub u)

end OAI.NumberTheory.Langlands.FundamentalCurve.Seat
