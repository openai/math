module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Raw
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Lenses comparing multiplier systems

Graduated algebras match across a lens. Then so do the actions of
carriers, including when a carrier is represented by a fraction.
Here we consider only the case of precisely matching grades at all
terms. (This suffices for a vertical comparison on corresponding
decks. For a comparison projectable to a subdeck, use two gradings;
corresponding grade pieces need agree only when retained.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open CategoryTheory.Langlands

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N}

variable (L : Lens e U e') {G : Type} [AddCommGroup G]

/-- Comparison of graded algebras. -/
structure Grade (R : Graded B.N G) (R' : ∀ i, Graded (B' i).N G) where
  v (g : G) : L.Cross (R.v g) (fun i => (R' i).v g)
  mul {g h k : G} (a : g + h = k) :
    L.Pas (L.tensor (v g) (v h)) (v k) (R.mul a) (fun i => (R' i).mul a)
  unit : L.Pas L.unit (v 0) R.unit.hom (fun i => (R' i).unit.hom)

namespace Grade

variable {L} {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
variable (C : L.Grade R R')

variable (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')
variable {g h k : G}

def CarRel (f : Car R B.A g X Y)
    (f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)) : Prop :=
  L.Rel x (L.tensor y (C.v g)) f.arr (fun i => (f' i).arr)

def CarSail (f : Car R B.A g X Y) (p : ∀ i, (B' i).Arr (X' i) (X' i))
    (f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)) : Prop :=
  L.Sail x (L.tensor y (C.v g)) f.arr p (fun i => (f' i).arr)

theorem eta :
    L.Pas x (L.tensor x (C.v 0)) (R.eta X).hom (fun i => ((R' i).eta (X' i)).hom) :=
  (L.runit_inv x).seq ((L.pas_aid x).tensor C.unit)

theorem join (a : g + h = k) :
    L.Pas (L.tensor (L.tensor x (C.v h)) (C.v g)) (L.tensor x (C.v k))
      (R.join X a) (fun i => (R' i).join (X' i) a) :=
  (L.assoc ..).seq ((C.mul ((add_comm h g).trans a)).wl x)

theorem pure {f : B.Arr X Y} {f' : ∀ i, (B' i).Arr (X' i) (Y' i)}
    (hf : L.Rel x y f f') :
    C.CarRel x y (Car.pure R B.A f) (fun i => Car.pure _ _ (f' i)) :=
  hf.seq (C.eta y).rel

theorem zero (g : G) : C.CarRel x y (0 : Car _ _ g _ _) (fun _ => 0) := L.rel_zero ..

variable {C x y z}
variable {f : Car R B.A g X Y} {f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)}
variable {p : ∀ i, (B' i).Arr (X' i) (X' i)}

theorem CarRel.arr (hf : C.CarRel x y f f') :
    L.Rel x (L.tensor y (C.v g)) f.arr (fun i => (f' i).arr) := hf

theorem CarSail.arr (hf : C.CarSail x y f p f') :
    L.Sail x (L.tensor y (C.v g)) f.arr p (fun i => (f' i).arr) := hf

theorem CarRel.add {m : Car R B.A g X Y}
    {m' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)}
    (hf : C.CarRel x y f f') (hm : C.CarRel x y m m') :
    C.CarRel x y (f + m) (fun i => f' i + m' i) :=
  hf.arr.add hm.arr

theorem CarRel.neg (hf : C.CarRel x y f f') : C.CarRel x y (-f) (fun i => -f' i) := hf.arr.neg

theorem CarRel.regrade (hf : C.CarRel x y f f') (a : g = h) :
    C.CarRel x y (f.regrade a) (fun i => (f' i).regrade a) := by cases a; exact hf

theorem CarRel.act (hf : C.CarRel x y f f') (a : h + g = k) :
    L.Rel (L.tensor x (C.v h)) (L.tensor y (C.v k)) (f.act a)
      (fun i => (f' i).act a) :=
  (hf.arr.wr _).seq (C.join y a).rel

theorem CarRel.thenTo {m : Car R B.A h Y Z}
    {m' : ∀ i, Car (R' i) (B' i).A h (Y' i) (Z' i)}
    (hf : C.CarRel x y f f') (hm : C.CarRel y z m m') (a : g + h = k) :
    C.CarRel x z (f.thenTo m a) (fun i => (f' i).thenTo (m' i) a) :=
  hf.arr.seq (hm.act a)

theorem CarRel.whiskL (hf : C.CarRel x y f f') (z : L.Cross Z Z') :
    C.CarRel (L.tensor z x) (L.tensor z y) (f.whiskL Z)
      (fun i => (f' i).whiskL (Z' i)) :=
  (hf.arr.wl z).seq (L.assoc_inv ..).rel

theorem CarSail.regrade (hf : C.CarSail x y f p f') (a : g = h) :
    C.CarSail x y (f.regrade a) p (fun i => (f' i).regrade a) := by cases a; exact hf

theorem CarSail.act (hf : C.CarSail x y f p f') (a : h + g = k) :
    L.Sail (L.tensor x (C.v h)) (L.tensor y (C.v k)) (f.act a)
      (fun i => (B' i).A.wr (p i) _)
      (fun i => (f' i).act a) :=
  (hf.arr.wr _).seq (C.join y a).rel

theorem CarSail.thenTo {m : Car R B.A h Y Z}
    {m' : ∀ i, Car (R' i) (B' i).A h (Y' i) (Z' i)}
    (hf : C.CarSail x y f p f') (hm : C.CarRel y z m m') (a : g + h = k) :
    C.CarSail x z (f.thenTo m a) p (fun i => (f' i).thenTo (m' i) a) :=
  hf.arr.seq (hm.act a)

theorem CarSail.whiskL (hf : C.CarSail x y f p f') (z : L.Cross Z Z') :
    C.CarSail (L.tensor z x) (L.tensor z y) (f.whiskL Z)
      (fun i => (B' i).A.wl _ (p i))
      (fun i => (f' i).whiskL (Z' i)) :=
  (hf.arr.wl z).seq (L.assoc_inv ..).rel


omit [Serre.Available] in
private theorem whiskR_formula (f : Car R B.A g X Y) (Z : B.N) :
    (f.whiskR Z).arr =
      B.A.wr f.arr Z ≫ₐ
      B.F.map (tBraid _ _).hom ≫ₐ B.F.map (tAssoc _ _ _).inv ≫ₐ
      B.F.map ((tBraid _ _).inv ▷ₐ _) := by
  change B.F.map _ ≫ₐ (B.A.wl _ _ ≫ₐ B.F.map _) ≫ₐ B.F.map _ = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc, ← B.A.wr_braid, Mor.seq_assoc]

theorem CarRel.whiskR (hf : C.CarRel x y f f') (z : L.Cross Z Z') :
    C.CarRel (L.tensor x z) (L.tensor y z) (f.whiskR Z)
      (fun i => (f' i).whiskR (Z' i)) := by
  simp only [CarRel, whiskR_formula]
  exact (hf.arr.wr z).seq
    ((L.braid ..).rel.seq ((L.assoc_inv ..).rel.seq ((L.braid_inv y z).wr _).rel))

theorem CarSail.whiskR (hf : C.CarSail x y f p f') (z : L.Cross Z Z') :
    C.CarSail (L.tensor x z) (L.tensor y z) (f.whiskR Z)
      (fun i => (B' i).A.wr (p i) _)
      (fun i => (f' i).whiskR (Z' i)) := by
  simp only [CarSail, whiskR_formula]
  exact (hf.arr.wr z).seq
    ((L.braid ..).rel.seq ((L.assoc_inv ..).rel.seq ((L.braid_inv y z).wr _).rel))


end Grade

/-- A paired atom. -/
structure Atom (G : Type) where
  g : G
  aux : B.N
  aux' : ∀ i, (B' i).N
  cross : L.Cross aux aux'

/-- A paired packet. -/
structure Pkt (G : Type) where
  idx : Fidx
  term : idx → L.Atom G

namespace Atom

variable {L} (x y : L.Atom G)

@[instance_reducible]
def left : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom B.N G := ⟨x.g, x.aux⟩

@[instance_reducible]
def right (i : I) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Atom (B' i).N G := ⟨x.g, x.aux' i⟩

@[instance_reducible]
def mul : L.Atom G where
  g := x.g + y.g
  aux := x.aux ⊗ₒ y.aux
  aux' i := x.aux' i ⊗ₒ y.aux' i
  cross := L.tensor x.cross y.cross

end Atom

namespace Pkt

variable {L} (p q : L.Pkt G)

@[instance_reducible]
def left : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt B.N G := ⟨p.idx, fun k => (p.term k).left⟩

@[instance_reducible]
def right (i : I) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Pkt (B' i).N G := ⟨p.idx, fun k => (p.term k).right i⟩

@[instance_reducible]
def single (x : L.Atom G) : L.Pkt G := ⟨.one, fun _ => x⟩

@[instance_reducible]
def mul : L.Pkt G :=
  ⟨.prod p.idx q.idx, fun ij => (p.term ij.1).mul (q.term ij.2)⟩

/-- Diagonal auxiliary endomorphisms, used as denominators. -/
abbrev AuxEnd := ∀ i k, (B' i).Arr ((p.term k).aux' i) ((p.term k).aux' i)

def dwr (d : p.AuxEnd) : (p.mul q).AuxEnd :=
  fun i ij => (B' i).A.wr (d i ij.1) _

def dwl (d : q.AuxEnd) : (p.mul q).AuxEnd :=
  fun i ij => (B' i).A.wl _ (d i ij.2)

end Pkt

section Den

variable (x : L.Cross X X')

/-- Iso denominator. -/
def Den (d : ∀ i, (B' i).Arr (X' i) (X' i)) : Prop :=
  ((L.clasp x).map (L.clasp x) (fun i => (e' i).map (d i))).IsIso

variable {L x} {d : ∀ i, (B' i).Arr (X' i) (X' i)}

theorem Sail.den {y : L.Cross Y Y'} {f f'} (hf : L.Sail x y f d f') :
    L.Den x d := hf.clasp.isIso

theorem Den.zero (hd : L.Den x d) (y : L.Cross Y Y') :
    L.Sail x y 0 d (fun _ => 0) := by
  rw [sail_iff]
  refine ⟨hd, ?_⟩
  simp

theorem Den.wr (hd : L.Den x d) (y : L.Cross Y Y') :
    L.Den (L.tensor x y) (fun i => (B' i).A.wr (d i) _) :=
  ((hd.zero x).wr y).den

theorem Den.wl (hd : L.Den x d) (y : L.Cross Y Y') :
    L.Den (L.tensor y x) (fun i => (B' i).A.wl _ (d i)) :=
  ((hd.zero x).wl y).den

end Den

namespace Grade

variable {L} {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
variable (C : L.Grade R R')

variable (x y : L.Atom G) (p q : L.Pkt G)

def value : L.Cross (x.left.val R) (fun i => (x.right i).val (R' i)) :=
  L.tensor x.cross (C.v x.g)

def EntRel (f : Ent R B.A x.left y.left)
    (f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)) : Prop :=
  C.CarRel x.cross y.cross f f'

def EntSail (f : Ent R B.A x.left y.left) (d : ∀ i, (B' i).Arr (x.aux' i) (x.aux' i))
    (f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)) : Prop :=
  C.CarSail x.cross y.cross f d f'

def MatRel (f : Mat R B.A p.left q.left)
    (f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)) : Prop :=
  ∀ j k, C.EntRel (p.term j) (q.term k) (f.at j k) (fun i => (f' i).at j k)

/-- Entrywise fraction compatibility with an auxiliary denominator on each row. -/
structure MatSail (f : Mat R B.A p.left q.left) (d : p.AuxEnd)
    (f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)) : Prop where
  den (j : p.idx) : L.Den (p.term j).cross (fun i => d i j)
  ent (j : p.idx) (k : q.idx) :
    C.EntSail (p.term j) (q.term k) (f.at j k) (fun i => d i j) (fun i => (f' i).at j k)

variable {C x y} {z : L.Atom G}

variable {f : Ent R B.A x.left y.left}
variable {f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)}
variable {d : ∀ i, (B' i).Arr (x.aux' i) (x.aux' i)}

theorem EntRel.car (hf : C.EntRel x y f f') :
    C.CarRel x.cross y.cross f f' := hf

theorem EntRel.eval (hf : C.EntRel x y f f') :
    L.Rel (C.value x) (C.value y) f.eval
      (fun i => (f' i).eval) :=
  hf.car.act _

theorem EntRel.wr (hf : C.EntRel x y f f') (z : L.Atom G) :
    C.EntRel (x.mul z) (y.mul z) (f.wr z.left)
      (fun i => (f' i).wr (z.right i)) :=
  (hf.car.whiskR z.cross).regrade _

theorem EntRel.wl (hf : C.EntRel x y f f') (z : L.Atom G) :
    C.EntRel (z.mul x) (z.mul y) (f.wl z.left)
      (fun i => (f' i).wl (z.right i)) :=
  (hf.car.whiskL z.cross).regrade _

theorem EntRel.seq {g : Ent R B.A y.left z.left}
    {g' : ∀ i, Ent (R' i) (B' i).A (y.right i) (z.right i)}
    (hf : C.EntRel x y f f') (hg : C.EntRel y z g g') :
    C.EntRel x z (f.seq g) (fun i => (f' i).seq (g' i)) :=
  hf.car.thenTo hg.car _

theorem EntSail.car (hf : C.EntSail x y f d f') :
    C.CarSail x.cross y.cross f d f' := hf

theorem EntSail.eval (hf : C.EntSail x y f d f') :
    L.Sail (C.value x) (C.value y) f.eval
      (fun i => (B' i).A.wr (d i) _)
      (fun i => (f' i).eval) :=
  hf.car.act _

theorem EntSail.wr (hf : C.EntSail x y f d f') (z : L.Atom G) :
    C.EntSail (x.mul z) (y.mul z) (f.wr z.left)
      (fun i => (B' i).A.wr (d i) _)
      (fun i => (f' i).wr (z.right i)) :=
  (hf.car.whiskR z.cross).regrade _

theorem EntSail.wl (hf : C.EntSail x y f d f') (z : L.Atom G) :
    C.EntSail (z.mul x) (z.mul y) (f.wl z.left)
      (fun i => (B' i).A.wl _ (d i))
      (fun i => (f' i).wl (z.right i)) :=
  (hf.car.whiskL z.cross).regrade _

theorem EntSail.seq {g : Ent R B.A y.left z.left}
    {g' : ∀ i, Ent (R' i) (B' i).A (y.right i) (z.right i)}
    (hf : C.EntSail x y f d f') (hg : C.EntRel y z g g') :
    C.EntSail x z (f.seq g) d (fun i => (f' i).seq (g' i)) :=
  hf.car.thenTo hg.car _

theorem EntSail.den (hf : C.EntSail x y f d f') :
    L.Den x.cross d := hf.car.arr.den

variable (C x y)

theorem entSail_zero (hd : L.Den x.cross d) : C.EntSail x y 0 d (fun _ => 0) :=
  hd.zero _

theorem ent_zero : C.EntRel x y 0 (fun _ => 0) := C.zero ..

theorem ent_ofEq (a : x.g = y.g)
    {f : B.Arr x.aux y.aux} {f' : ∀ i, (B' i).Arr (x.aux' i) (y.aux' i)}
    (hf : L.Rel x.cross y.cross f f') :
    C.EntRel x y (Ent.ofEq _ _ a f) (fun i => Ent.ofEq _ _ a (f' i)) :=
  (C.pure _ _ hf).regrade _

theorem ent_id : C.EntRel x x (Ent.id _ _ _) (fun _ => Ent.id _ _ _) :=
  C.ent_ofEq _ _ rfl (L.rel_aid _)

end Grade
end OAI.NumberTheory.Langlands.LatticeModifications.Lens
