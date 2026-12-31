module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Regatta
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Steering.Steer
public import OAI.NumberTheory.Langlands.BUP.Inlet

/-!
# Packing an enhanced row

A diagram-shaped enhanced row over ultraproducts (`Nick`), with both legs and
each cash mask stated via fleets. Thus squares from a pre-quotient row.
Through an inlet, get regattas on panels or points, relating the cloths dry and wet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open DG _root_.CategoryTheory Filter BUP

set_option autoImplicit false

set_option backward.isDefEq.lazyProjDelta false

variable {M : Type}
variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
    [∀ i, Stable (C i)] [∀ i, Stable (D i)] {K : BUP U C} {L : BUP U D}

variable {J : Shape}

-- Isolate the cash field (there's an expensive definitional equality through Hom).
abbrev Shifts (a : Nick M K.cat (J ⤇ L.cat))
    (w : ∀ i, Nick M (C i) (J ⤇ D i))
    (s : K.Fleet L (fun i => (w i).src) a.src)
    (t : K.Fleet L (fun i => (w i).tgt) a.tgt) :=
  ∀ m, s.Shift t (fun i => (w i).cash m) (a.cash m)

structure Oars (a : Nick M K.cat (J ⤇ L.cat))
    (w : ∀ i, Nick M (C i) (J ⤇ D i)) where
  src : K.Fleet L (fun i => (w i).src) a.src
  tgt : K.Fleet L (fun i => (w i).tgt) a.tgt
  cash : Shifts a w src tgt

namespace Oars

section
variable {a : Nick M K.cat (J ⤇ L.cat)}
    {w : ∀ i, Nick M (C i) (J ⤇ D i)} (o : Oars a w)

def path : Nick M K.pre (J ⤇ L.pre) :=
  ⟨o.src.path,o.tgt.path,fun m => (o.cash m).path⟩

private lemma square {A B A' B' : DGCat.{0}} {x : Nick M A (J ⤇ B)}
    {y : Nick M A' (J ⤇ B')} {f : Enh A A'} {g : Enh B B'}
    (r : Fleet.Face f g x.src y.src) (s : Fleet.Face f g x.tgt y.tgt)
    (h : ∀ m, Fleet.Comm r s (x.cash m) (y.cash m)) :
    x.Square y (.mk f) ((DMap.mk g).diag J) := by
  rw [DMap.diag_mk,Nick.square_mk,Nick.pre_eq,Nick.post_eq]
  exact ⟨Row.isoMk r s h⟩

lemma dry : o.path.Square a (.mk K.q) ((DMap.mk L.q).diag J) :=
  square o.src.dry o.tgt.dry (fun m => (o.cash m).dry)

lemma wet i : o.path.Square (w i) (K.eval i).arr ((L.eval i).arr.diag J) :=
  square (o.src.wet i) (o.tgt.wet i) (fun m => (o.cash m).wet i)

variable {p : I → Prop} {x : ∀ i, p i → (C i).Obj} {X : K.cat.Obj}

lemma floats (b : K.Moor p x X) (j : J.Obj) :
    Buoyed ((a.eval X).map (vert _ j).h)
      (fun i h => ((w i).eval (x i h)).map (vert _ j).h)
      ((o.src.ferry j).sail b) := by
  refine ⟨(o.tgt.ferry j).sail b,fun m => ⟨((o.cash m).move j).cargo b,?_⟩⟩
  exact Eventually.of_forall fun i h => ((o.cash m).move j).sees_cargo b i h

end

variable {G : Graph} {H : I → Graph} {d : ∀ i, G.Dap (H i)}
variable {x : ∀ i, (H i).Rep (C i).Obj} {X : G.Rep K.cat.Obj}
    (b : K.Inlet d x X)

section line

open Probe
variable {σ : Type} {n : σ → ℕ}
    {a : Nick M K.cat (cat ℚ n L.cat)}
    {w : ∀ i, Nick M (C i) (cat ℚ n (D i))} (o : Oars a w)

include o b

lemma line (l) : Nonempty (Regatta d (a.sheet X (panel ℚ n _))
    (fun i (_ : True) => (w i).sheet (x i) (panel ℚ n _)) l) := by
  refine ⟨fun _ _ => True,fun _ => eventually_true l,fun v x _ =>
    ⟨_,fun _ _ => trivial,fun _ => id,(o.src.ferry (Steering.post x)).sail (b.moor v),
      o.floats (b.moor v) (Steering.post x)⟩,?_,?_⟩
  · intro v x y f _ _
    obtain ⟨m⟩ := Steering.turn o.src f
    exact ⟨m.cargo (b.moor v),
      Eventually.of_forall fun i h _ => m.sees_cargo (b.moor v) i h⟩
  · intro v v' e
    refine Eventually.of_forall fun x _ _ =>
      ⟨(o.src.ferry (Steering.post x)).carry (b.haul e),Eventually.of_forall fun i z h k => ?_⟩
    exact ((o.src.ferry (Steering.post x)).sees_carry (b.haul e) i h k).trans
      (congrArg _ (b.sees e i z h k))

end line

section point

variable {T : Type} [SmallCategory T]
abbrev peg (T : Type) [SmallCategory T] (j : J.Obj) (A : DGCat.{0}) :=
  (Functor.const T).obj (vert A j).h

variable {a : Nick M K.cat (J ⤇ L.cat)}
    {w : ∀ i, Nick M (C i) (J ⤇ D i)} (o : Oars a w)
include o b

lemma point (j : J.Obj) (l) : Nonempty (Regatta d (a.sheet X (peg T j _))
    (fun i (_ : True) => (w i).sheet (x i) (peg T j _)) l) := by
  let f := o.src.ferry j
  refine ⟨fun _ _ => True,fun _ => eventually_true l,fun v _ _ =>
    ⟨_,fun _ _ => trivial,fun _ => id,f.sail (b.moor v),o.floats (b.moor v) j⟩,?_,?_⟩
  · intro v _ _ _ _ _
    let u := f.sail (b.moor v)
    exact ⟨u.straight,Eventually.of_forall fun i h _ =>
      Moor.Haul.sees_straight (m := u) i h⟩
  · intro v v' e
    exact Eventually.of_forall fun _ _ _ =>
      ⟨f.carry (b.haul e),Eventually.of_forall fun i z h k =>
        (f.sees_carry (b.haul e) i h k).trans (congrArg _ (b.sees e i z h k))⟩

end point

end Oars
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
