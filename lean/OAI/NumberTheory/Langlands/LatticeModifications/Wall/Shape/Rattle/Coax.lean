module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ArchActor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleMap

/-!
# The finite precision coax and Portico

One-shot assembly avoiding choices of full lifts on the arrow groupoid:
make sure the two raw atlas maps from the chart come from joined pairs,
and, on the arrow universal, solve *once* for actor transport to one lower precision.

After reducing precision by just one more unit, uniqueness gives automatically
a functor on the restricted groupoid. Note we do not invoke uniqueness in the
original precision, only uniqueness *of the reduction*. Consistency in reductions
allows further arbitrary finite lowering.

The resulting Arch, whether or not the slots have any wavering in their marks,
is for the literal trait inputs (both sides). In case slots being exchanged
have exact accuracy, we can use this Arch to transfer nudge tests (later).

Terminology:
coax = the roof chart and new raw atlas map,
tuned = the above criterion on that data.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R}

section
variable {F H : R.Alg} {l m : ℕ∞}

/-- An actor that carries one raw atlas point to another. -/
structure Haul (q : S.inputs F) (x y : S.atlas l F) (a : S.Actor l F) : Prop where
  fits : a.Fits q
  act : fits.act x = y

namespace Haul

variable {q : S.inputs F} {x y z : S.atlas l F} {a b : S.Actor l F}

lemma map (h : Haul q x y a) (f : F ⟶ H) :
    Haul (S.inputs.map f q) ((S.atlas _).map f x) ((S.atlas _).map f y) (Actor.map f a) :=
  ⟨h.fits.map f,by rw [← h.fits.map_act,h.act]⟩

lemma lower (h : Haul q x y a) (e : m ≤ l) :
    Haul q ((S.forget e).app x) ((S.forget e).app y) (Actor.lower e a) :=
  ⟨h.fits.lower _,by rw [← h.fits.forget_act,h.act]⟩

lemma mul (g : Haul q y z b) (h : Haul q x y a) : Haul q x z (b*a) :=
  ⟨g.fits.mul h.fits,by rw [Actor.Fits.act_mul g.fits h.fits,h.act,g.act]⟩

end Haul
end

lemma Match.input {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
    (h : r.Match A B) {F} (t : R.Coord F) :
    r.Matches (A.T.input.app t) (B.T.input.app t) := fun j => (h.eval t j).symm

/-- Both raw atlas maps, on the same port cover, at level m.
The new raw coordinates are user-supplied; we will turn them into
an Arch at levels n, given extra room up to k for actor precision.
-/
structure Coax (r : S.Rattle) {T : Trait S} {m : ℕ} (M : Model (Layer.plain S m) T) where
  U : Space R.k
  src : U ⟶ M.space
  y : U ⟶ r.dst.atlas m

namespace Coax

variable {r : S.Rattle} {T : Trait S} {m : ℕ} {M : Model (Layer.plain S m) T}
  (c : r.Coax M) (T' : Trait r.dst) {F H : R.Alg}

def t : c.U ⟶ R.line := c.src ≫ M.flexBase

def x : c.U ⟶ S.atlas m := c.src ≫ M.map ≫ (Layer.plain S m).base

abbrev g := M.gd.restrict c.src

lemma base_eq (b : c.g.arr F) :
    c.t.app b.left = c.t.app b.right := by
  have h := congrArg Prod.fst <| Reframe.map_act_eq
    ((M.gd.restrictMap c.src).trans M.gdMap) b
  exact h

lemma haulX (b : c.g.arr F) :
    Haul (T.input.app (c.t.app b.left)) (c.x.app b.left) (c.x.app b.right) b.val.actor := by
  let a := (M.gd.restrictMap c.src).trans M.gdMap
  have : (a.arr.app b).actor = b.val.actor := Actor.lower_refl _
  rw [← this]
  exact ⟨Reframe.map_fits a b, congrArg Prod.snd (Reframe.map_act_eq a b)⟩

def Thrum {l : ℕ∞} (e : l ≤ m) (b : c.g.arr F) (v : r.dst.Actor l F) : Prop :=
  r.Rivets (Actor.lower e b.val.actor) v ∧
    Haul (T'.input.app (c.t.app b.left)) ((r.dst.forget e).app (c.y.app b.left))
      ((r.dst.forget e).app (c.y.app b.right)) v

/-- Raw map coherence with a precision reserve. -/
structure Tuned (k : ℕ∞) (e : k ≤ m) : Prop where
  cover : M.param.ZarNear c.src
  correspond {F : _} (t : R.Coord F) : r.Matches (T.input.app t) (T'.input.app t)
  joins {F : _} (u : c.U F) : r.Joins (T.input.app (c.t.app u)) (c.x.app u) (c.y.app u)
  sounds {F : _} (b : c.g.arr F) : ∃ v, c.Thrum T' e b v

variable {c T'} {k l : ℕ∞} {e : k ≤ m} {b b' : c.g.arr F}
  {v w : r.dst.Actor k F}

lemma Thrum.map (h : c.Thrum T' e b v) (f : F ⟶ H) :
    c.Thrum T' e (c.g.arr.map f b) (Actor.map f v) := by
  constructor
  · change r.Rivets (Actor.lower _ (Actor.map _ _)) _
    erw [Actor.lower_map]
    exact h.1.map f
  · have hm := h.2.map f
    rw [← T'.input.naturality,← c.t.naturality] at hm
    rw [← (r.dst.forget e).naturality, ← c.y.naturality] at hm
    rw [← (r.dst.forget e).naturality, ← c.y.naturality] at hm
    exact hm

lemma Thrum.comp (h : c.Thrum T' e b v) (h' : c.Thrum T' e b' w) (eq : b.right = b'.left) :
    c.Thrum T' e (c.g.comp b b' eq) (w*v) := by
  constructor
  · change r.Rivets (Actor.lower _ (_ * _)) _
    erw [map_mul]
    exact h'.1.mul h.1
  · refine Haul.mul ?_ h.2
    change Haul (T'.input.app (c.t.app b.left)) _ _ _
    rw [c.base_eq b, eq]
    exact h'.2

lemma Thrum.lower (h : c.Thrum T' e b v) (i : l ≤ k) :
    c.Thrum T' (i.trans e) b (Actor.lower i v) := by
  constructor
  · erw [← Actor.lower_lower _ e i]
    exact h.1.lower i
  · have hm := h.2.lower i
    rw [r.dst.forget_forget,r.dst.forget_forget] at hm
    exact hm

variable (t : c.Tuned T' k e) (i : l+1 ≤ k)

include t in
lemma Thrum.unique (h : c.Thrum T' e b v) (h' : c.Thrum T' e b w) :
    Actor.lower (le_self_add.trans i) v = Actor.lower (le_self_add.trans i) w := by
  have g := (c.haulX b).lower e
  exact unique_rivets g.fits h.2.fits (t.correspond _) h'.2.fits h.1 h'.1
    g.act h.2.act h'.2.act i

def Tuned.send (b : c.g.arr F) : r.dst.Actor l F :=
  Actor.lower (le_self_add.trans i) (t.sounds b).choose

lemma Thrum.send (h : c.Thrum T' e b v) :
    t.send i b = Actor.lower (le_self_add.trans i) v :=
  ((t.sounds b).choose_spec).unique t i h

lemma Tuned.send_thrum (b : c.g.arr F) :
    c.Thrum T' ((le_self_add.trans i).trans e) b (t.send i b) :=
  (t.sounds b).choose_spec.lower _

lemma Tuned.send_map (b : c.g.arr F) (f : F ⟶ H) :
    t.send i (c.g.arr.map f b) = Actor.map f (t.send i b) := by
  rw [((t.sounds b).choose_spec.map f).send t, Actor.lower_map]
  rfl

lemma Tuned.send_comp (b b' : c.g.arr F) (eq : b.right = b'.left) :
    t.send i (c.g.comp b b' eq) = t.send i b' * t.send i b := by
  rw [((t.sounds b).choose_spec.comp (t.sounds b').choose_spec eq).send t,map_mul]
  rfl

variable {n : ℕ} (j : n + (1:ℕ∞) ≤ k)

def target (c : r.Coax M) {n : ℕ} (e' : (n:ℕ∞) ≤ m) :
    c.U ⟶ (Layer.plain r.dst n).space :=
  Space.prod.lift c.t (c.y ≫ r.dst.forget e')

def Tuned.arch : Arch M (Layer.plain r.dst n) T' c.src where
  tgt := c.target ((le_self_add.trans j).trans e)
  base _ := rfl
  cover := t.cover
  map := {
    arr := {
      app b := ⟨(c.target ((le_self_add.trans j).trans e)).app b.left, t.send j b, (t.send_thrum j b).2.fits⟩
      naturality f b := Reframe.Arrow.ext
        ((c.target ((le_self_add.trans j).trans e)).naturality f b.left) (t.send_map j b f)
    }
    src _ := rfl
    tgt b := Prod.ext (c.base_eq b) (t.send_thrum j b).2.act
    comp b b' eq := Reframe.Arrow.ext rfl (t.send_comp j b b' eq)
  }

end Coax
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
