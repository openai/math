module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
public import OAI.NumberTheory.Langlands.BUP.Issue

/-!
# Sales in sampled representations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

open CategoryTheory DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} {G H : Graph}

/-- Matching representations on each edge eventually, through
designated fractions. -/
structure Hint (S : Signal G H) (U : UFrame I)
    (x : ∀ i, G.Rep (C i).Obj) (y : ∀ i, H.Rep (C i).Obj) where
  ok (v : G.Obj) (i : I) : Prop
  full (v) : ∀ᶠ i in U.f, ok v i
  iso (v i) : ok v i → ((x i).obj v ≅ (y i).obj (S.v v))
  law {v w} (e : G.edge v w) (p : S.paths e) :
    ∀ᶠ i in U.f, ∀ h k,
      IsIso (S.peg (y i) e p) ∧
      S.peg (y i) e p ≫ (iso v i h).inv ≫ (x i).map e ≫ (iso w i k).hom =
      (y i).map (S.num e p)

variable {S : Signal G H}
variable [∀ i, Stable (C i)] {K : BUP U C}

open Classical in
lemma extract {x : G.Rep K.pre.Obj} {y : H.Rep K.pre.Obj}
    (v : K.Valid) (t : K.Thin)
    (h : S.Hint U (fun i => x.post (K.eval i).h) (fun i => y.post (K.eval i).h)) :
    Nonempty (S.Carry (x.post K.q.h) (y.post K.q.h)) := by
  let a u : x.obj u ⟶ y.obj (S.v u) :=
    K.hom (fun i => if p : h.ok u i then (h.iso u i p).hom else 0)
  let b u : y.obj (S.v u) ⟶ x.obj u :=
    K.hom (fun i => if p : h.ok u i then (h.iso u i p).inv else 0)
  let d := v.evExact t
  refine ⟨⟨fun u => ⟨K.q.h.map (a u),K.q.h.map (b u),?_,?_⟩,?_,?_⟩⟩
  rotate_left 2
  · intro u w e p
    rw [peg_post]
    apply d.map_isIso
    filter_upwards [h.full u,h.full w,h.law e p] with i hi ki law
    rw [← peg_post]
    exact (law hi ki).1
  · intro u w e p
    rw [peg_post]
    change K.q.h.map _ ≫ K.q.h.map _ ≫ K.q.h.map _ ≫ K.q.h.map _ = K.q.h.map _
    simp only [← Functor.map_comp]
    apply d.map_eq
    filter_upwards [h.full u,h.full w,h.law e p] with i hi ki law
    simpa [peg_post,a,b,hi,ki] using (law hi ki).2
  all_goals
    rw [← Functor.map_comp, ← K.q.h.map_id]
    apply d.map_eq
    filter_upwards [h.full u] with i hi
    simp [a,b,hi]

theorem publish {x : ∀ i, G.Rep (C i).Obj} {y : ∀ i, H.Rep (C i).Obj}
    {X : G.Rep K.cat.Obj} {Y : H.Rep K.cat.Obj}
    (v : K.Valid) (t : K.Thin)
    (a : K.Issues x X) (b : K.Issues y Y)
    (h : ∀ {x' y'}, (∀ i, x' i ≅ x i) → (∀ i, y' i ≅ y i) →
      Nonempty (S.Hint U x' y')) :
    Nonempty (S.Carry X Y) := by
  obtain ⟨_,e,f⟩ := a
  obtain ⟨_,g,k⟩ := b
  obtain ⟨c⟩ := extract v t (h (fun i => (e i).some) (fun i => (g i).some)).some
  exact ⟨(c.left f.some.symm).right k.some.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
