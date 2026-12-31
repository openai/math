module

public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.CategoryTheory.Langlands.Fidx
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Raw multiplier packets

Paper 4 `comparison-models`, `microscope`. Matrix category at **one component**
of a supply. This file defines the core data & operations; laws and further
operations in other files.

We formulate a general packet algebra over a commutative graded algebra in a
passive symmetric tensor category `N`, with arrows extended to active arrows
(`Active.TensorActive`; e.g. spectator amplification). Application to a supply of
tokens: grade = `Token → ℤ`; piece zero outside finite Boolean words. Multiplication
is zero for non-disjoint words. This totalizes the packet algebra, so it has e.g.
a whiskering with no prerequisites. The disjointness condition reappears when
one needs positivity or estimates for packet values.

* `Graded N G`: passive commutative `G`-graded algebra, zeroth piece unit.
* `Car R A g X Y`: an arrow from auxiliary `X` to auxiliary `Y` carrying grade `g`.
* `Atom N G`: grade + auxiliary.
* `Ent R A x y`: carrier in degree difference of atoms.
* `Pkt N G`: finite family of atoms.
* `Mat R A p q`: family-indexed matrix of `Ent`.

Notation-free to avoid proliferation of tensor symbols: `.mul`, `.wl`, `.wr`.
Use `.seq` for diagrammatic composition on `Mat`; `Ent.seq` on entries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

/-- A passive commutative graded algebra with zeroth piece the unit. -/
structure Graded (N : Ac.{0}) (G : Type) [Tensor N] [AddCommGroup G] where
  v : G → N
  unit : IsoA (tUnit N) (v 0)
  mul {g h k} : g + h = k → Mor (v g ⊗ₒ v h) (v k)
  assoc {a b c g h k} (e : a + b = g) (d : g + c = k) (e' : b + c = h) (d' : a + h = k) :
    mul e ▷ₐ v c ≫ₐ mul d =
    (tAssoc _ _ _).hom ≫ₐ v a ◁ₐ mul e' ≫ₐ mul d'
  braid {g h k} (e : g + h = k) (d : h + g = k) :
    mul e = (tBraid _ _).hom ≫ₐ mul d
  lunit (g) :
    unit.hom ▷ₐ v g ≫ₐ mul (zero_add g) = (tLUnit _).hom
  runit (g) :
    v g ◁ₐ unit.hom ≫ₐ mul (add_zero g) = (tRUnit _).hom

/-- One summand: a grade and an auxiliary. -/
structure Atom (N : Ac.{0}) (G : Type) where
  g : G
  aux : N

/-- A packet: a finite family of atoms. -/
structure Pkt (N : Ac.{0}) (G : Type) where
  idx : Fidx
  term : idx → Atom N G

variable {N C : Ac.{0}} {G : Type}

namespace Pkt

@[instance_reducible]
def single (x : Atom N G) : Pkt N G := ⟨.one, fun _ => x⟩

@[instance_reducible]
def atom (g : G) (X : N) : Pkt N G := single ⟨g, X⟩

@[instance_reducible]
def zero (N G) : Pkt N G := ⟨.zero, Empty.elim⟩

@[instance_reducible]
def plus (p q : Pkt N G) : Pkt N G :=
  ⟨.sum p.idx q.idx, Sum.rec p.term q.term⟩

end Pkt

variable [Tensor N] [AddCommGroup G] (R : Graded N G) {F : AF N C} (A : Active F)

namespace Atom

@[instance_reducible]
def mul (x y : Atom N G) : Atom N G := ⟨x.g + y.g, x.aux ⊗ₒ y.aux⟩

@[instance_reducible]
def unit (N : Ac.{0}) (G : Type) [Tensor N] [AddCommGroup G] : Atom N G := ⟨0, tUnit N⟩

@[instance_reducible]
def val (x : Atom N G) : N := x.aux ⊗ₒ R.v x.g

end Atom

namespace Pkt

@[instance_reducible]
def mul (p q : Pkt N G) : Pkt N G :=
  ⟨.prod p.idx q.idx, fun ij => (p.term ij.1).mul (q.term ij.2)⟩

@[instance_reducible]
def unit (N : Ac.{0}) (G : Type) [Tensor N] [AddCommGroup G] : Pkt N G := single (Atom.unit N G)

end Pkt

namespace Graded

/-- Unit of the graded monad. -/
def eta (X : N) : IsoA X (X ⊗ₒ R.v 0) :=
  (tRUnit X).symm.trans ((IsoA.refl X).tensor R.unit)

/-- Multiplication of the graded monad. -/
def join (X : N) {g h k : G} (e : g + h = k) : Mor ((X ⊗ₒ R.v h) ⊗ₒ R.v g) (X ⊗ₒ R.v k) :=
  (tAssoc _ _ _).hom ≫ₐ X ◁ₐ R.mul ((add_comm h g).trans e)

end Graded

/-- Carrying arrow from `X` to `Y` in grade `g`. See `Car.arr`. -/
def Car (_R : Graded N G) (_A : Active F) (g : G) (X Y : N) : Type :=
  Mor (F X) (F (Y ⊗ₒ _R.v g))

/-- Entry of a matrix. -/
abbrev Ent (x y : Atom N G) := Car R A (y.g - x.g) x.aux y.aux

/-- Matrix of entries between the terms of two packets. Use as function `f i j`,
or `f.at i j` for rewriting. -/
def Mat (p q : Pkt N G) : Type := ∀ i j, Ent R A (p.term i) (q.term j)

variable {R A} {g h k : G} {X Y Z : N}

namespace Car

/-- Construct a carrier. -/
def mk (f : Mor (F X) (F (Y ⊗ₒ R.v g))) : Car R A g X Y := f

/-- Underlying active arrow. -/
def arr (f : Car R A g X Y) : Mor (F X) (F (Y ⊗ₒ R.v g)) := f

instance : AddCommGroup (Car R A g X Y) :=
  inferInstanceAs (AddCommGroup (Mor _ _))

/-- Change grade along equality. -/
def regrade (f : Car R A g X Y) (e : g = h) : Car R A h X Y := e ▸ f

/-- Grade-zero lifting of an auxiliary arrow. -/
def pure (R : Graded N G) (A : Active F) (f : Mor (F X) (F Y)) : Car R A 0 X Y :=
  mk (f ≫ₐ F.map (R.eta Y).hom)

/-- Evaluate on a grade. -/
def act (f : Car R A h X Y) (e : g + h = k) :
    Mor (F (X ⊗ₒ R.v g)) (F (Y ⊗ₒ R.v k)) :=
  A.wr f.arr (R.v g) ≫ₐ F.map (R.join Y e)

/-- Compose two carriers to a given grade. -/
def thenTo (f : Car R A g X Y) (f' : Car R A h Y Z) (e : g + h = k) :
    Car R A k X Z :=
  mk (f.arr ≫ₐ f'.act e)

/-- Whisker left. -/
def whiskL (Z : N) (f : Car R A g X Y) : Car R A g (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  mk (A.wl Z f.arr ≫ₐ F.map (tAssoc _ _ _).inv)

/-- Whisker right. -/
def whiskR (f : Car R A g X Y) (Z : N) : Car R A g (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
  mk (F.map (tBraid _ _).hom ≫ₐ (whiskL Z f).arr ≫ₐ F.map ((tBraid _ _).inv ▷ₐ _))

end Car

namespace Ent

variable {x y z : Atom N G}

/-- Pure auxiliary arrow at matching grade. -/
def ofEq (R : Graded N G) (A : Active F) (e : x.g = y.g)
    (f : Mor (F x.aux) (F y.aux)) : Ent R A x y :=
  (Car.pure R A f).regrade (by rw [e, sub_self])

def id (R : Graded N G) (A : Active F) (x : Atom N G) : Ent R A x x :=
  ofEq R A rfl (aid _)

def seq (f : Ent R A x y) (f' : Ent R A y z) : Ent R A x z :=
  f.thenTo f' (by rw [add_comm, sub_add_sub_cancel])

def eval (f : Ent R A x y) : Mor (F (x.val R)) (F (y.val R)) :=
  f.act (add_sub_cancel x.g y.g)

def wl (z : Atom N G) (f : Ent R A x y) : Ent R A (z.mul x) (z.mul y) :=
  (f.whiskL z.aux).regrade (add_sub_add_left_eq_sub _ _ _).symm

def wr (f : Ent R A x y) (z : Atom N G) : Ent R A (x.mul z) (y.mul z) :=
  (f.whiskR z.aux).regrade (add_sub_add_right_eq_sub _ _ _).symm

end Ent

/-- Dependent delta-function (extend by zero to any index). -/
def onlyAt {ι : Type} {β : ι → Type} [∀ i, Zero (β i)] (i : ι) (b : β i) (j : ι) : β j :=
  open Classical in if h : i = j then h ▸ b else 0

namespace Mat

variable {p q r : Pkt N G}

instance : AddCommGroup (Mat R A p q) :=
  inferInstanceAs (AddCommGroup (∀ i j, Ent R A (p.term i) (q.term j)))

def «at» (f : Mat R A p q) (i : p.idx) (j : q.idx) : Ent R A (p.term i) (q.term j) :=
  f i j

/-- One possible nonzero entry per row. -/
def rows (φ : p.idx → q.idx) (f : ∀ i, Ent R A (p.term i) (q.term (φ i))) : Mat R A p q :=
  fun i => onlyAt (φ i) (f i)

/-- One possible nonzero entry per column. -/
def cols (φ : q.idx → p.idx) (f : ∀ j, Ent R A (p.term (φ j)) (q.term j)) : Mat R A p q :=
  fun i j => onlyAt (β := fun i => Ent R A (p.term i) (q.term j)) (φ j) (f j) i

def id (R : Graded N G) (A : Active F) (p : Pkt N G) : Mat R A p p :=
  rows (fun i => i) (fun _ => Ent.id R A _)

def seq (f : Mat R A p q) (g : Mat R A q r) : Mat R A p r :=
  fun i k => ∑ j, (f.at i j).seq (g.at j k)

def wl (r : Pkt N G) (f : Mat R A p q) : Mat R A (r.mul p) (r.mul q) :=
  fun i j =>
    onlyAt (β := fun k => Ent R A ((r.mul p).term i) ((r.mul q).term (k, j.2)))
      i.1 ((f.at i.2 j.2).wl (r.term i.1)) j.1

def wr (f : Mat R A p q) (r : Pkt N G) : Mat R A (p.mul r) (q.mul r) :=
  fun i j =>
    onlyAt (β := fun k => Ent R A ((p.mul r).term i) ((q.mul r).term (j.1, k)))
      i.2 ((f.at i.1 j.1).wr (r.term i.2)) j.2

/-- Pairwise commutation of all underlying active arrows. -/
def Commute {s : Pkt N G} (f : Mat R A p q) (g : Mat R A r s) : Prop :=
  ∀ i j k l, A.Commute (f.at i j).arr (g.at k l).arr

end Mat

end OAI.NumberTheory.Langlands.LatticeModifications
