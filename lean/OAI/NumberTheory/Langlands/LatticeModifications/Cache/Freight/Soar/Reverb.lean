module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Puff
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship.Passage

/-! Two joint flashes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory
open Wharf

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J M : Type} {F G : Face} {d : Bool}
variable {x : Ceiling K I M F G} {y : Ceiling K J M F G}

namespace Soar

variable {c : Soar x y d}
variable {σ : Type} [Fintype σ] {D : σ → ℕ} {a : Lab.Stencil σ F}
variable {E : Unit → ℕ} {b : Lab.Stencil Unit G}
variable {j : LensDial c.staticP D a} {l : LensDial c.dynP E b}
variable (w : Drum j l)

open Probe Projector ArithmeticShtukas.Galley

theorem packet_shift {S : Theme I} {T : Theme J}
    {X : Years K S} {Y : Years K T} {m : S.Records} {n : T.Records}
    {U : UFrame I} {V : UFrame J}
    (p : (bill X U F m).test.Pencil D a)
    (q : (bill Y V F n).test.Pencil D a)
    (i : Line ℚ D) :
    (p.f.obj i).val.tag.width = (q.f.obj i).val.tag.width := by
  funext s
  by_cases hs : s ∈ F
  · exact congrFun ((p.label i.obj.level).trans (q.label i.obj.level).symm) ⟨s,hs⟩
  · exact ((p.f.obj i).ok.approaches.supports s hs).trans
      ((q.f.obj i).ok.approaches.supports s hs).symm

variable {p : x.w.Parcel} {q : y.w.Parcel}

variable (c) in
structure Pitch (a : CoreGrain K I) (p : x.w.Parcel) (q : y.w.Parcel) (v : CoreGrain K I) : Prop where
  left : x.w.On (c.left a) p
  right : y.w.On (c.right a) q
  width : p.val.tag.width = q.val.tag.width
  grow : x.w.Grow (c.left v)

namespace Drum

abbrev Slip (p : x.w.Parcel) (q : y.w.Parcel) :=
  Strip w.band p.val.box q.val.box

abbrev leaf (a : CoreGrain K I) (f : w.Slip p q) :
    w.play.Leaf (c.left a) p (c.right a) q :=
  (w.z.stamp.mul (w.band.seed a)).mul f

end Drum

theorem pitch_bill (j : LensDial c.staticP D a) (i : Line ℚ D) {s v}
    (left : x.w.On (c.left s) (j.src.pencil.f.obj i))
    (right : y.w.On (c.right s) (j.tgt.pencil.f.obj i)) (grow : x.w.Grow (c.left v)) :
    Pitch c s (j.src.pencil.f.obj i) (j.tgt.pencil.f.obj i) v :=
  ⟨left,right,packet_shift j.src.pencil j.tgt.pencil i,grow⟩

variable [GeneralizedBooleanAlgebra M]

variable (j l) in
structure Fair : Prop extends Ready c where
  reg : x.b.Regular (flute j l)
  reg' : y.b.Regular (flute' j l)

variable (g : Fair j l) {s v : CoreGrain K I}
include g

theorem held (f : w.Slip p q) (h : Pitch c s p q v) :
    Airship.Held d (w.leaf s f) v where
  front := w.play.X.nest d (markL j l) g.reg h.left h.grow
  back := w.play.Y.nest d (markR j l) g.reg' h.right (c.rises h.grow)
  cost := Eventually.of_forall fun i => by
    have t := congrArg (s.width + ·) h.width
    have z := congrArg (v.width + ·) (packet_shift l.src.pencil l.tgt.pencil (bundle _ i))
    cases d
    · exact congrArg₂ (· + ·) t z
    · exact congrArg₂ (· + ·) z t

variable [LowSaleAPI]

abbrev ring (f : w.Slip p q) (h : Pitch c s p q v) : Pulse w.play.gate
    (x.b.post (flute j l) d (c.left s) p (c.left v))
    (y.b.post (flute' j l) d (c.right s) q (c.right v)) :=
  (held w g f h).pulse (g.toReady.playable w)
