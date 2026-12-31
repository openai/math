module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Animator
public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-! # Animator family

Groupoid with equal source and target, the extension of the group of
changes of frame by the approximate tangent affine action (contact
collar variant). Here over an arbitrary base with tag and dilation
(divisibility hypothesis).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape

variable {R : Roster} {S : Shape R} {l : ℕ∞} {X : Space R.k}

/-- Input for an animator family. -/
structure Current (S : Shape R) (l : ℕ∞) (X : Space R.k) where
  pos : 0 < l
  q : X ⟶ S.inputs
  d : X ⟶ R.line
  dvd {A} (x : X A) (j) : let e : R.Coord A := d.app x; e*e ∣ q.app x j

namespace Current

variable (C : Current S l X) {A B : R.Alg}

abbrev Fit (x : X A) (u : S.Animator l A) :=
  u.Okay C.pos (C.d.app x) (C.q.app x)

abbrev Mul (x : X A) :=
  Animator.Mul (S := S) C.pos (C.d.app x)

@[ext]
structure Arrow (C : Current S l X) (A : R.Alg) where
  x : X A
  u : S.Animator l A
  fit : C.Fit x u

def arr : Space R.k where
  obj A := Arrow C A
  map f a := ⟨X.map f a.x, Animator.map f a.u, by
    rw [Fit,C.d.naturality,C.q.naturality]
    exact a.fit.map f⟩
  map_id _ := Arrow.ext (X.map_id _) (Animator.map_id _)
  map_comp _ _ _ := Arrow.ext (X.map_comp ..) (Animator.map_comp ..)

def src : C.arr ⟶ X where
  app := Arrow.x
  naturality _ _ := rfl

def id : X ⟶ C.arr where
  app x := ⟨x, 1, Animator.okay_one ..⟩
  naturality f _ := Arrow.ext rfl (Animator.map_identity f).symm

def revert (a : Arrow C A) : Arrow C A :=
  ⟨a.x, _, (a.fit.rev (C.dvd _)).1⟩

def inv : C.arr ⟶ C.arr where
  app := C.revert
  naturality f a := by
    have p := (a.fit.rev (C.dvd _)).2.1.map f
    rw [Animator.map_identity, ← C.d.naturality] at p
    exact Arrow.ext rfl
      ((((C.arr.map f a).fit.rev (C.dvd _)).2.2).cancel p).symm

def comp (a b : Arrow C A) (h : a.x = b.x) : Arrow C A :=
  let hb : C.Fit a.x b.u := h.symm ▸ b.fit
  ⟨a.x, _, (hb.mul (C.dvd _) _).okay hb a.fit⟩

lemma mul (a b : Arrow C A) (h : a.x = b.x) :
    C.Mul a.x b.u a.u (C.comp a b h).u :=
  let hb : C.Fit a.x b.u := h.symm ▸ b.fit
  hb.mul (C.dvd _) _

def gd : GD X where
  arr := C.arr
  src := C.src
  tgt := C.src
  id := C.id
  inv := C.inv
  comp := C.comp
  map_comp f a b h := by
    have p := (C.mul a b h).map f
    rw [← C.d.naturality] at p
    exact Arrow.ext rfl (p.unique (C.mul (C.arr.map f a) (C.arr.map f b) _))


  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  id_comp x a h :=
    Arrow.ext h ((C.mul (C.id.app x) a h).unique (Animator.right ..))
  comp_id a x h :=
    Arrow.ext rfl ((C.mul a (C.id.app x) h).unique (Animator.left ..))
  comp_inv a h :=
    Arrow.ext rfl ((C.mul a (C.revert a) h).unique (a.fit.rev (C.dvd _)).2.2)
  inv_comp a h :=
    Arrow.ext rfl ((C.mul (C.revert a) a h).unique (a.fit.rev (C.dvd _)).2.1)
  assoc a b c h i := by
    let k : b.x = c.x := Eq.trans h.symm i
    have p : C.Mul a.x c.u b.u (C.comp b c k).u :=
      (show a.x = b.x from h).symm ▸ C.mul b c k
    exact Arrow.ext rfl (p.assoc (C.mul ..) (C.mul a b h) (C.mul (C.comp a b h) c i)).symm

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

