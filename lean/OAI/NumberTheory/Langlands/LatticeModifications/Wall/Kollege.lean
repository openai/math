module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Threading
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measurement
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Offset

/-!
# Criterion for access to the exchange roofs (measurement part)

A `Kollege` specifies which price shifts can be used. `Kollege.Sound`
is the interface to produce them and use the measurement and needle-sheet consequences.
Separate interface for transporting prices/sites along chamber recuts.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Exchange

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle

variable {A : Ordnance S} {r : S.Rattle} {F : FieldOver R.toGround}
  {C : Scene S F} {D : Scene r.dst F}

namespace Hot

/-- A square witnessing the crossing of the two positions in the actual strings. -/
def Sashed (z : r.Hot) (x : C.Strings) (y : D.Strings) (d : Square R.n R.E F.W) : Prop :=
  d.Wraps z.a.x z.a.y (C.tag (r.left z.h)) (C.tag (r.right z.h))
    ((x z.i).lat ((r.tip z.i).fst z.h).castSucc)
    ((x z.i).lat ((r.tip z.i).fst z.h).succ)
    ((x z.i).lat ((r.tip z.i).snd z.h).succ)
    ((y z.i).lat ((r.tip z.i).vertex ((r.tip z.i).fst z.h).succ))

/-- Signed offset for the crossing, priced at the old weights. The orientation is
_old to new_ on both legs (so we **negate** the reverse offset for the first leg). -/
def toll (z : r.Hot) (C : Scene S F) (d : Square R.n R.E F.W) (w : S.Panel → ℝ) : ℝ :=
  w (r.left z.h) * (-d.swap.offset z.a.y z.a.x (C.tag (r.right z.h)) (C.tag (r.left z.h))) +
    w (r.right z.h) * d.offset z.a.x z.a.y (C.tag (r.left z.h)) (C.tag (r.right z.h))

end Hot

/-- At every applicable measurement the correction divisor reads exactly the exchange
voltage. `measure` already includes the factor converting the normalized base parameter
units back to absolute valuations; there is no division by the depth here. -/
def Hdr.Voltage (h : r.Hdr A) : Prop :=
  ∀ (Y : A.Rig) (hy : h.On Y.cell)
    ⦃F : FieldOver R.toGround⦄ ⦃C : Scene S F⦄ ⦃D : Scene r.dst F⦄ ⦃t⦄,
    A.Active C t → r.Agrees C D →
    ∀ (x : C.Framed) (s : A.D.Stone),
      ∃ (y : D.Framed) (d : r.Hot → Square R.n R.E F.W),
        r.Tied x.strings y.strings ∧ (∀ z : r.Hot, z.Sashed x.strings y.strings (d z)) ∧
        ∀ w, Y.M.measure Y.r t x.pilot s (h.fee _ hy w) = ∑ z : r.Hot, z.toll C (d z) w

end Shape.Rattle

namespace Kollege

structure Sound (k : Kollege) (R : Roster) : Prop where
  exists_hdr {S : Shape R} (r : S.Rattle) (A : Ordnance S) :
    A.Armed → A.Body → ∀ o : r.Spark A, o.Valid → ∃ h, k.accept r A h
  valid {S : Shape R} {r : S.Rattle} {A : Ordnance S} {h : r.Hdr A} :
    k.accept r A h → h.Valid
  voltage {S : Shape R} {r : S.Rattle} {A : Ordnance S} {h : r.Hdr A} :
    k.accept r A h → h.Voltage
  threads {S : Shape R} {r : S.Rattle} {A : Ordnance S} {h : r.Hdr A} :
    k.accept r A h → h.Threads
  separated {S : Shape R} {r : S.Rattle} {A : Ordnance S} {h : r.Hdr A} :
    k.accept r A h → ∀ ⦃F⦄ ⦃C : Scene S F⦄ ⦃t⦄, A.Active C t → r.Open C

end Kollege

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
