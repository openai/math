module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Etch
public import OAI.NumberTheory.Langlands.BUP.Issue

/-!
# Coaching for a mixed streak
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open _root_.Filter _root_.CategoryTheory DG PIT

variable {D : Type} [AddCommGroup D] {eff : D → Prop} {Q : Graph} {u : Tilt eff}
local notation "H" => Q.box (relief eff)

lemma Tilt.Coaches.postIso {A B : Type*} [Category* A] [Category* B] {F F' : A ⥤ B}
    {x : (H).Rep A} {y : Ray ((H).Rep A)}
    (h : u.Coaches (x.post F) (y.post F)) (e : F ≅ F') :
    u.Coaches (x.post F') (y.post F') := by
  apply (h.iso (x.postIso e)).of_tracks
  exact ⟨⟨fun t => (y.obj t).postIso e.symm,
    fun s => by ext v; exact e.inv.naturality ((y.seg s).app v)⟩⟩

variable {J : Type} {U : UFrame J} {C : J → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C}

lemma coaches_quot {x : (H).Rep K.pre.Obj} {y : Ray ((H).Rep K.pre.Obj)}
    (v : K.Valid) (t : K.Thin)
    (he : ∀ᶠ i in U.f, u.Coaches (x.post (K.eval i).h) (y.post (K.eval i).h)) :
    u.Coaches (x.post K.q.h) (y.post K.q.h) := by
  classical
  let W (i) := u.Coaches (x.post (K.eval i).h) (y.post (K.eval i).h)
  let g (a) (b) : (y.obj a).obj b ⟶ x.obj ((u.turn Q a).obj b) :=
    K.hom (fun i => if h : W i then (h.some.app a).hom.app b else 0)
  have j a b i (h : W i) : (K.eval i).h.map (g a b) = (h.some.app a).hom.app b :=
    (K.eval_hom _ i).trans (dite_eq_left h)
  have q := v.evExact t
  have iso (a b) : IsIso (K.q.h.map (g a b)) := by
    refine q.map_isIso (he.mono (fun i h => ?_))
    rw [j _ _ i h]
    exact (Graph.Rep.isoAt (h.some.app a) b).isIso_hom
  have nat (a) {b c} (f : (H).edge b c) :
      K.q.h.map ((y.obj a).map f) ≫ K.q.h.map (g a c) =
        K.q.h.map (g a b) ≫ K.q.h.map (x.map ((u.turn Q a).map f)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine q.map_eq (he.mono (fun i h => ?_))
    rw [Functor.map_comp, Functor.map_comp, j _ _ i h, j _ _ i h]
    exact (h.some.app a).hom.naturality f
  refine ⟨⟨fun a => Graph.Rep.isoMk (fun b => @asIso _ _ _ _ _ (iso a b)) (nat a),
    fun s b => ?_⟩⟩
  change K.q.h.map ((y.seg s).app b) ≫ K.q.h.map (g s.r b) =
    K.q.h.map (g s.l b) ≫ K.q.h.map (x.map (u.edge Q s b))
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine q.map_eq (he.mono (fun i h => ?_))
  rw [Functor.map_comp, Functor.map_comp, j _ _ i h, j _ _ i h]
  exact h.some.nat s b

lemma Publishes.guides {F : ∀ i, C i ⟶ (shape ⤇ C i)} {S : ∀ i, Streak (C i)}
    {T : Streak K.cat} {x : ∀ i, (H).Rep (C i).Obj} {X : (H).Rep K.cat.Obj}
    (p : Publishes K F S T)
    (v : K.Valid) (t : K.Thin)
    (h : K.Issues x X) (e : ∀ᶠ i in U.f, u.Guides (S i) (x i)) :
    u.Guides T X := by
  obtain ⟨y, a, ⟨b⟩⟩ := h.to_arr
  obtain ⟨Z, q, w⟩ := p.pre
  have m : u.Coaches (y.post K.q.h) ((Z.on y).post K.q.h) := by
    refine coaches_quot v t (e.mono (fun i g => ?_))
    exact ((Tilt.Guides.of_iso (a i).some g).of_tracks (w i y)).postIso (K.eval i).hArr
  apply Tilt.Guides.of_iso b.symm
  exact (m.postIso (DMap.hMk K.q).symm).of_tracks (q y).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
