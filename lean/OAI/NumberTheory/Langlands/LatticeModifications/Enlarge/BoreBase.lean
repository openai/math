module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Contract

/-!
# Bore recipe for more bare coefficients

Given a bare station and boosts of its coefficient eyes:
larger seed edges, at limiting widths. As for the bonus edges these are
all multiplier/active-wire arrows (for the larger coefficients),
with the seed storage rule formed using `covers`.

We give here the raw annual action; forming the enlarged Studio also
needs a tester/roll as on the original bonus edges. That will be
specified by `Frame` (all epochs and terms, even if some early years
are ill behaved; any liveness).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open _root_.CategoryTheory DG
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

abbrev Boosts (P : Bonus.Port K T) := ∀ i, Boost (P.v.lamp i)

structure Edge (b : Boosts P) (x y : Grain P.M.N) where
  shoot (i) : Ent (P.M.R i) (b i).active (x.atom i) (y.atom i)
  width : x.width ≤ y.width
  supports : ∀ᶠ i in P.U.f, (b i).covers (P.H.region i) (P.bill.edict.region i) (shoot i).arr

section
variable (P) (x : Grain P.M.N)
abbrev wad := P.bill.stamp.batch.mul x.box
abbrev plate := (wad P x).mul
abbrev screen (p) := P.v.obj (plate P x p)
end

section
variable {b : Boosts P} {x y : Grain P.M.N}

/-- A shot seen as a 1×1 matrix. -/
def Edge.mat (f : Edge b x y) (i : I) :
    Mat (P.M.R i) (b i).active (x.box i) (y.box i) :=
  fun _ _ => f.shoot i

/-- Edge sandwiched in the stamp before valuation, now larger. -/
def Edge.stamped (f : Edge b x y) (p) (i : I) :
    Mat (P.M.R i) (b i).active (plate P x p i) (plate P y p i) :=
  ((f.mat i).wl (P.bill.stamp.batch i)).wr (p i)

/-- Edge action between larger annual values on any packet. -/
def Edge.stroke (f : Edge b x y) (p) (i : I) :
    Mor ((b i).push (screen P x p i)) ((b i).push (screen P y p i)) :=
  tube (b i) (f.stamped p i)

end

/-- Format of a bonus-edge Studio to which a Bore may be applied. -/
structure Frame (P : Bonus.Port K T) where
  book : Program P.M P.U Idle P.F
  seed : Graph
  live (x : seed.Obj) (p : book.Packet) : Prop
  grain (x : seed.Obj) : Grain P.M.N
  shoot {x y} (f : seed.edge x y) : Shoot P.M (grain x) (grain y)
  width {x y} (f : seed.edge x y) : (grain x).width ≤ (grain y).width
  supports {x y} (f : seed.edge x y) :
    ∀ᶠ i in P.U.f, (P.M.bench i).s.Supports (P.H.region i) ((shoot f).val i).arr

namespace Frame

/-- Typical frame: on the bonus-edge graph. -/
abbrev bonus (P : Bonus.Port K T) (book : Program P.M P.U Idle P.F)
    (live : P.V → book.Packet → Prop) : Frame P where
  book := book
  seed := P.seed
  live := live
  grain x := x.val
  shoot f := f.shoot
  width f := f.width
  supports f := f.supports

variable (F : Frame P)

abbrev obj (x : F.seed.Obj) (p : F.book.Packet) := screen P (F.grain x) p.val.box

structure Sound : Prop where
  uses {p q : F.book.Packet} (f : p ⟶ q) :
    (F.book.rep f).Uses P.U P.bill.edict.region
  bounded (x : F.seed.Obj) (p : F.book.Packet) (h : F.live x p) :
    (P.U.ranked _).ok (F.obj x p)

def amap (x : F.seed.Obj) {p q : F.book.Packet} (f : p ⟶ q) (i : I) :
    Mor (F.obj x p i) (F.obj x q i) :=
  P.v.map ((F.book.rep f).wl (wad P (F.grain x))) i

variable {x y : F.seed.Obj}

def stroke (f : F.seed.edge x y) (p : F.book.Packet) (i : I) :
    Mor (F.obj x p i) (F.obj y p i) :=
  P.v.map (((F.shoot f).mx.wl P.bill.stamp.batch).wr p.val.box) i

/-- An edge gives an edge in the larger graph. -/
def enter (b : Boosts P) (f : F.seed.edge x y) :
    Edge b (F.grain x) (F.grain y) where
  shoot i := .mk ((b i).map ((F.shoot f).val i).arr)
  width := F.width f
  supports := (F.supports f).mono fun i h => (b i).old h

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
