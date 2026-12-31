module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.SocketOps

/-! Motion from a pad through both static and dynamic stamp changes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube
variable {a : Tube l H M} (d : Bool)
variable {p q s : Batch M.N}

structure Raise (m : a.Manifest) (k : Road a.stamp s)
    (r : Road p q) (v : Grain M.N) : Prop where
  slide : a.Slide d m r v
  bolt : a.Bolt d m k q v

namespace Raise

variable {d} {m : a.Manifest} {k : Road a.stamp s} {r : Road p q} {v w : Grain M.N}
variable (h : a.Raise d m k r v)

def deck : a.pool d p v ≅ (a.dial s).pool d q v :=
  h.slide.deck ≪≫ h.bolt.deck

include h

theorem path : m.Path h.deck := h.slide.path.trans h.bolt.path

theorem start : a.Pad d p v := h.slide.pad.ends.1

theorem stop : (a.dial s).Pad d q v := h.bolt.pad.ends.2

variable {n : a.Manifest} {R S G : Region M}

theorem along (l : a.Raise d n k r w)
    (ru : roadUses a.U R r) (ku : roadUses a.U S k)
    {g : Shoot M v w} (gu : g.tape.Uses a.U G)
    (rg : Apart a.U R G) (sg : Apart a.U S G) :
    Carry h.deck l.deck (a.along d p g) ((a.dial s).along d q g) :=
  (h.slide.along l.slide ru gu rg).trans (h.bolt.along l.bolt ku gu sg)

omit h
theorem across {X : Type} {E : X → X → Type} {x y : X} {r : Tour E x y}
    (i j : Tour.View E (Tape M))
    (h : a.Raise d m k (r.map i) v) (l : a.Raise d n k (r.map j) v)
    (f : ∀ x, Tape M (i.obj x) (j.obj x))
    (sq : r.All fun {x y} e => ((f x).seq (j.edge e)).Same a.U ((i.edge e).seq (f y)))
    (ku : roadUses a.U S k) (fu : (f y).Uses a.U G) (sg : Apart a.U S G) :
    Carry h.deck l.deck (a.across d (f x) v) ((a.dial s).across d (f y) v) :=
  (Slide.across i j h.slide l.slide f sq).trans (h.bolt.across l.bolt ku fu sg)

