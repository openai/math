module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.Thread

/-!
# Reading threads on rows
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}

variable (u)

lemma core : (u.toCore e).comp (x.take e) = u.toSeed e :=
  Graph.Map.box_comp ..

lemma clip : (u.toClip e).comp (u.clips.forget e) = u.toSeed e :=
  Graph.Map.box_comp ..

def rowDap (i) : u.part.graph.Dap (u.row i).core.graph where
  ok a := (u.clips.clip i).ok (u.inClip.obj a)
  has f := (u.clips.clip i).has (u.inClip.map f)
  obj a h := ⟨a.seed.val.retake (π i) (a.width i),h⟩
  map _ h _ _ := ⟨_,h⟩

def seedDap (e : D → Prop) (i) : (u.part.seeds e).Dap ((u.row i).core.seeds e) where
  ok v := (u.rowDap i).ok v.1
  has f := (u.clips.lift e i).has ((u.toClip e).map f)
  obj v h := ((u.rowDap i).obj v.1 h,v.2)
  map
    | .horizontal f d, h, a, b => .horizontal ((u.rowDap i).map f h a b) d
    | .vertical _ f, _, _, _ => .vertical _ f

theorem total (h : u.clips.Valid) : Graph.Dap.Total W.f (u.seedDap e) where
  ok := ((h.total e).pre (u.toClip e)).ok
  has := ((h.total e).pre (u.toClip e)).has

open Limits in
def gloss {C : Type*} [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
    (i) (y : ((u.row i).seeds e).Rep C) :
    (u.seedDap e i).Gloss (((u.clips.lift e i).fill y).pre (u.toClip e))
      (y.pre ((u.row i).take e)) where
  iso v a := (u.clips.lift e i).iso y ((u.toClip e).obj v) a
  nat f h a b := by
    have := (u.clips.lift e i).nat y ((u.toClip e).map f) h a b
    cases f <;> exact this

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage
