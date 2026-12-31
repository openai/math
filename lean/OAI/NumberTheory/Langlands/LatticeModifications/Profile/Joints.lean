module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rattle
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Vertex
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic

/-!
# Joining matrix data across a tip

Given two arrays of vertex data, there's exactly one way they could
correspond via a square: vertices unchanged except in the three places
interacting with that square, and the four square entries read directly
from those places. `Tip.Joins` says indeed unchanged and square valid.

`Tip.Rivets`: actor data unchanged except on the two edges.
No regularity or layer hypotheses needed to define these relations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open Exchange

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A B : Type} [CommRing A] [CommRing B]

namespace VertexData

/-- All linear-chain matrix entries, indexed by vertex (last included). -/
def beam (x : P.VertexData A) : P.Vertex → Gauge n E A :=
  Fin.lastCases x.last (fun i => x.before (.inl i))

@[simp] lemma beam_last (x : P.VertexData A) : x.beam (Fin.last _) = x.last := by
  simp [beam]

@[simp] lemma beam_cast (x : P.VertexData A) (j : P.Leg) :
    x.beam j.castSucc = x.before (.inl j) := by simp [beam]

lemma beam_ext {x y : P.VertexData A} (h : ∀ j, x.beam j = y.beam j)
    (e : ∀ i, x.before (.inr i) = y.before (.inr i)) : x = y := by
  refine ext ?_ (by simpa using h (Fin.last _))
  rintro (i|i)
  · simpa using h i.castSucc
  · exact e i

@[simp] lemma beam_map (x : P.VertexData A) (f : A →+* B) (j) :
    (map f x).beam j = Gauge.map f (x.beam j) := by
  cases j using Fin.lastCases <;> simp

end VertexData

namespace Tip
variable (t : P.Tip) {a : TipData n E} (h : t.info = some a)

/-- Vertices unaffected: exclude immediate neighborhood. -/
def Cold (j : ℕ) : Prop :=
  ∀ a, t.info = some a → j ≠ a.pre.length ∧ j ≠ a.pre.length+1 ∧ j ≠ a.pre.length+2

/-- Edges unaffected. -/
def Cool (j : ℕ) : Prop :=
  ∀ a, t.info = some a → j ≠ a.pre.length ∧ j ≠ a.pre.length+1

def square (h : t.info = some a) (x : P.VertexData A) (y : t.dst.VertexData A) :
    Square n E A where
  g := x.before (.inl (t.snd h))
  a := (x.before (.inl (t.fst h)))⁻¹ * y.before (.inl (t.symm.fst (t.symm_some h)))
  b := y.before (.inl (t.symm.snd (t.symm_some h)))
  c := y.beam (t.vertex (t.snd h).succ) * (x.beam (t.snd h).succ)⁻¹

structure Joins (tag : P.Panel → A) (x : P.VertexData A) (y : t.dst.VertexData A) : Prop where
  cold : ∀ j : P.Vertex, t.Cold j → x.beam j = y.beam (t.vertex j)
  aux : ∀ i, x.before (.inr i) = y.before (.inr i)
  valid {a : TipData n E} (h : t.info = some a) :
    (t.square h x y).Valid a.x a.y (tag (.inl (t.fst h))) (tag (.inl (t.snd h)))

variable {tag : P.Panel → A} {tag' : t.dst.Panel → A}

structure Rivets (u : P.Actors tag) (v : t.dst.Actors tag') : Prop where
  cool : ∀ j : P.Leg, t.Cool j →
    (u.edge (.inl j)).val = (v.edge (.inl (t.leg j))).val
  aux : ∀ i, (u.edge (.inr i)).val = (v.edge (.inr i)).val
  close : u.close = v.close

variable {x : P.VertexData A} {y : t.dst.VertexData A}
  {u : P.Actors tag} {v : t.dst.Actors tag'}

lemma symm_square (x : P.VertexData A) (y : t.dst.VertexData A) :
    t.symm.square (t.symm_some h) y x = (t.square h x y).swap := by
  refine Square.ext rfl ?_ rfl ?_
  · rw [square,square,Square.swap]
    dsimp only
    rw [mul_inv_rev,inv_inv]
    rfl
  · rw [square,square,Square.swap]
    dsimp only
    rw [mul_inv_rev,inv_inv]
    rfl

variable {t}
lemma square_map (x : P.VertexData A) (y : t.dst.VertexData A) (f : A →+* B) :
    t.square h (VertexData.map f x) (VertexData.map f y) = (t.square h x y).map f := by
  simp [square,Square.map]

lemma Joins.map (g : t.Joins tag x y) (f : A →+* B) {w}
    (hw : ∀ k, f (tag k) = w k) :
    t.Joins w (VertexData.map f x) (VertexData.map f y) where
  cold j hj := by simp only [VertexData.beam_map,g.cold j hj]
  aux i := congrArg (Gauge.map f) (g.aux i)
  valid h := by
    rw [square_map, ← hw, ← hw]
    exact (g.valid h).map f

private lemma edge_one (j) : ((1 : P.Actors tag).edge j).val = 1 := rfl

private lemma close_one : (1 : P.Actors tag).close = 1 := rfl

lemma Rivets.one : t.Rivets (tag := tag) (tag' := tag') 1 1 :=
  ⟨fun _ _ => by rw [edge_one,edge_one], fun _ => by rw [edge_one,edge_one],
   by rw [close_one,close_one]⟩

lemma Rivets.mul (g : t.Rivets u v) {u' v'} (g' : t.Rivets u' v') :
    t.Rivets (u*u') (v*v') :=
  ⟨fun j hj => congrArg₂ (· * ·) (g.cool j hj) (g'.cool j hj),
    fun i => congrArg₂ (· * ·) (g.aux i) (g'.aux i), congrArg₂ (· * ·) g.close g'.close⟩

lemma Rivets.map (g : t.Rivets u v) (f : A →+* B)
    {w : P.Panel → B} {w' : t.dst.Panel → B}
    (hw : ∀ k, f (tag k) = w k) (hw' : ∀ k, f (tag' k) = w' k) :
    t.Rivets (Actors.map f hw u) (Actors.map f hw' v) :=
  ⟨fun j hj => congrArg (Prod.map (Gauge.map f) (Gauge.map f)) (g.cool j hj),
    fun i => congrArg (Prod.map (Gauge.map f) (Gauge.map f)) (g.aux i), congrArg (Gauge.map f) g.close⟩

lemma joins_none (e : t.info = none) (tag : P.Panel → A) (x : P.VertexData A) :
    ∃ y, t.Joins tag x y := by
  rw [t.eq_refl e]
  exact ⟨x, fun _ _ => rfl, fun _ => rfl, fun {_} h => by cases h⟩

private lemma vertices (x : P.VertexData A) (t : P.Tip)
    (v : P.Vertex → Gauge n E A) :
    ∃ y : t.dst.VertexData A, (∀ i, x.before (.inr i) = y.before (.inr i)) ∧
      (∀ j, y.beam (t.vertex j) = v j) := by
  let y : t.dst.VertexData A := ⟨Sum.rec (fun i => v (t.vertex.symm i.castSucc)) (fun i => x.before (.inr i)),
    v (t.vertex.symm (Fin.last _))⟩
  refine ⟨y,fun _ => rfl, ?_⟩
  suffices ∀ j, y.beam j = v (t.vertex.symm j) from fun _ => this _
  intro j
  cases j using Fin.lastCases
  · rw [VertexData.beam_last]
  · rw [VertexData.beam_cast]

lemma joins_some (x : P.VertexData A) (d : Square n E A)
    (hd : d.Valid a.x a.y (tag (.inl (t.fst h))) (tag (.inl (t.snd h))))
    (hg : d.g = x.before (.inl (t.snd h))) :
    ∃ y, t.Joins tag x y ∧ t.square h x y = d := by
  let i := t.fst h
  let j := t.snd h
  obtain ⟨y,ha,hb⟩ := vertices x t (fun k =>
    if k.val = a.pre.length then x.beam k * d.a
    else if k.val = a.pre.length+1 then d.b
    else if k.val = a.pre.length+2 then d.c * x.beam k
    else x.beam k)

  have hs : t.square h x y = d := by
    refine Square.ext hg.symm ?_ ?_ ?_
    · rw [square]
      dsimp only
      rw [← VertexData.beam_cast, ← VertexData.beam_cast]
      change (x.beam i.castSucc)⁻¹ * y.beam (t.vertex i.castSucc) = _
      rw [hb,ite_eq_left (by rfl),inv_mul_cancel_left]
    · rw [square]
      dsimp only
      rw [← VertexData.beam_cast]
      change y.beam (t.vertex j.castSucc) = _
      rw [hb,ite_eq_right (by exact Nat.succ_ne_self _), ite_eq_left (by rfl)]
    · have e : j.succ.val = a.pre.length+2 := rfl
      change y.beam (t.vertex j.succ) * (x.beam j.succ)⁻¹ = _
      rw [hb,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left e,mul_inv_cancel_right]
  refine ⟨y, ⟨?_,ha,?_⟩, hs⟩
  · intro k hk
    obtain ⟨e,f,g⟩ := hk a h
    rw [hb,ite_eq_right e,ite_eq_right f,ite_eq_right g]
  · intro b hb
    obtain rfl : a = b := Option.some.inj (h.symm.trans hb)
    rwa [hs]

end Tip

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
