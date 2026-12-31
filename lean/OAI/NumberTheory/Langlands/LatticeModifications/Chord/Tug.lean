module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Rudder
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Echo

/-!
# A criterion for lifting actor frame comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Lab Kneeboard

variable {ι : Type} {L : Lab ι} {V : Venue L} {Q G : Graph}

namespace Tug

structure Heading (L : Lab ι) where
  obj : (ι → ℂ) → (ι → ℂ)
  good : Set.MapsTo obj L.tube L.tube

def harbor (L : Lab ι) : Heading L := ⟨id, fun _ h => h⟩

variable {p : Heading L}

def Heading.advance (p : Heading L) (v : ι → ℝ) (t : I) : Heading L :=
  ⟨glide v t ∘ p.obj, fun _ z => glide_tube.mpr (p.good z)⟩

def Inlet (V : Venue L) (p : Heading L) : Enh V.C V.C → Prop :=
  L.Access V.P.price (V.P.price ∘ p.obj)

abbrev Fleet (V : Venue L) (p : Heading L) (x : Diag G.shape (V.C ⇉ V.C)) :=
  ∀ a, Inlet V p (x.ob a)

abbrev log (X : Q.Rep V.C.Obj) := underlying V.C V.C ⋙ X.postMap

abbrev deck (X : Q.Rep V.C.Obj) (G : Graph) :=
  Crank.air V.C V.C G ⋙ Graph.Rep.postF X.postMap

structure Berth (V : Venue L) (X : Q.Rep V.C.Obj) : Prop where
  bench : ∃ n, V.P.Bench n
  small (i) : ∃ z ∈ L.tube, (V.P.price z).High (-(1/2)) (X.obj i) ∧
    (V.P.price z).Low (1/2) (X.obj i)
  write {p F H} : Inlet V p F → Inlet V p H → Double (log X) F H
  double {G p x y} : Fleet V p x → Fleet V p y → Double (deck X G) x y
  neg {G : Graph} {p x y} : Fleet V p x → Fleet V p y → (G.shape ⤇ (V.C ⇉ V.C)).NoNeg x y
  ray {G : Graph} (p : Heading L) v {x y : Ray (Diag G.shape (V.C ⇉ V.C))} :
    (∀ t, Fleet V (p.advance v t) (x.obj t)) →
    (∀ t, Fleet V (p.advance v t) (y.obj t)) →
    Double (Ray.mapping (deck X G)) x y

theorem berth [SealLaw] [Finite ι] {A : Scene L} {m : Seal.Mode}
    (r : A.Ready) (t : A.Tiny m) {n : ℕ} (b : (A.sec m).P.Bench n) :
    Berth (A.sec m) (A.gen m) := by
  have s : (A.sec m).Seated m := fun _ h => r.complete m h
  have c (p : Heading L) : L.Clear m ((A.sec m).P.price ∘ p.obj) :=
    fun _ h => s (p.good h)
  exact {
    bench := ⟨_, b⟩
    small i := by
      obtain ⟨z, h, k⟩ := t Unit (fun _ => i) (show 0 < (1:ℝ)/2 by norm_num)
      exact ⟨z, h, k ()⟩
    write := double_entry r t (c _)
    double := double_desk r t (c _)
    neg := neg_desk r t (c _)
    ray := by
      intro G p v x y
      have k : Beat L m (fun t => (A.sec m).P.price ∘ (p.advance v t).obj) :=
        ⟨fun _ => c _, fun h => (beat_tide b s v).close (p.good h)⟩
      exact double_ray_desk r t k }

open Crank Handle

def meter (A : G.Rep (Enh V.C V.C)) (X : Q.Rep V.C.Obj) :
    Scope (device A) (deck X G)
      (underlying V.C V.C ⋙ downwash (shadow A) X)
      (underlying V.C V.C ⋙ upwash (shadow A) X) :=
  ⟨Functor.isoWhiskerRight (scope A).src (Graph.Rep.postF X.postMap),
   Functor.isoWhiskerRight (scope A).tgt (Graph.Rep.postF X.postMap)⟩

variable {X : Q.Rep V.C.Obj} {A : G.Rep (Enh V.C V.C)} {r : Rudder Q G}

structure Armed (V : Venue L) (X : Q.Rep V.C.Obj)
    (A : G.Rep (Enh V.C V.C)) : Prop where
  berth : Berth V X
  staff (a) : Inlet V (harbor L) (A.obj a)

variable (b : Armed V X A)

namespace Armed

include b

variable {F H : Enh V.C V.C}

lemma left (h : Inlet V p F) : Fleet V p ((device A).L.h.obj F) := by
  intro a
  rw [left_obj]
  exact Lab.Access.comp h (access_on (b.staff a) p.obj p.good)

lemma right (h : Inlet V p F) : Fleet V p ((device A).R.h.obj F) := by
  intro a
  rw [right_obj]
  exact Lab.Access.comp (b.staff a) h

variable (d : Handle r (shadow A) X)

abbrev On (r : Rudder Q G) (A : G.Rep (Enh V.C V.C)) (X : Q.Rep V.C.Obj)
    (F : Enh V.C V.C) := Handle r (shadow A) ((log X).obj F)

abbrev Reads (d : Handle r (shadow A) X) (x : (device A).Cell)
    (u : On r A X x.X) :=
  (meter A X).Fits x (d.bank u)

lemma reading (h : Inlet V p F) (u : On r A X F) :
    ∃ i : Knuckle (device A) F, Reads d i.cell u :=
  (meter A X).seat (Fleet V p) (fun _ _ => b.berth.double) (b.left h) (b.right h) (d.bank u)

lemma align {x y : (device A).Cell}
    (h : Inlet V p x.X) (k : Inlet V p y.X)
    {u w} (e : Reads d x u) (f : Reads d y w)
    (q : ∃ i, u.Locks w (Iso.hom i)) :
    ∃ i : x.X ≅ y.X, Device.Joint x y i.hom := by
  obtain ⟨i, qi⟩ := q
  obtain ⟨j, rfl'⟩ := Double.liftIso (b.berth.write h h) (b.berth.write h k)
    (b.berth.write k h) (b.berth.write k k) i
  have k' : u.Locks w ((log X).map j.hom) := rfl' ▸ qi
  refine ⟨j, (meter A X).join (b.berth.double (b.left h) (b.right k)) e f ?_⟩
  exact d.bank_nat (η := (underlying _ _).map j.hom) k'

lemma ride (T : Ray (Enh V.C V.C)) (p : Heading L) (v)
    (h : ∀ t, Inlet V (p.advance v t) (T.obj t))
    (u : ∀ t, On r A X (T.obj t))
    (k : ∀ i : Seg, (u i.l).Locks (u i.r) ((log X).map (T.seg i))) :
    ∃ j : ∀ t, Knuckle (device A) (T.obj t),
      (∀ t, Reads d (j t).cell (u t)) ∧
      ∀ i : Seg, Device.Joint (j i.l).cell (j i.r).cell (T.seg i) := by
  refine (meter A X).flex (fun x => ∀ t, Fleet V (p.advance v t) (x.obj t))
    (fun _ _ => b.berth.ray p v) T
    ?_ ?_ (fun t => d.bank (u t)) ?_
  · exact fun t => b.left (h t)
  · exact fun t => b.right (h t)
  · intro i
    exact d.bank_nat (η := (underlying _ _).map (T.seg i)) (k i)

end Armed
end Tug
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
