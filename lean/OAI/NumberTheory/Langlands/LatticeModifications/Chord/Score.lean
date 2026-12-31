module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak

/-!
# Playing a fuller seed score
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG CategoryTheory


namespace Chord

variable {A B : Type} [Category.{0} A] [Category.{0} B]

namespace Lift

variable {P : A → Prop} {F : A ⥤ B} (h : ∀ {x y}, P x → P y →
  Function.Bijective (F.map (X := x) (Y := y)))

include h

theorem arrow {x y} (a : P x) (b : P y) {u v} (i : F.obj x ≅ u) (j : F.obj y ≅ v) (f : u ⟶ v) :
    ∃ g, F.map g ≫ j.hom = i.hom ≫ f := by
  obtain ⟨g,e⟩ := (h a b).2 (i.hom ≫ f ≫ j.inv)
  exact ⟨g, by rw [e]; simp⟩

theorem ray (y : Ray B) (a : A) (p : P a) (b : Nonempty (F.obj a ≅ y.obj 0))
    (obj : ∀ t, ∃ x, P x ∧ Nonempty (F.obj x ≅ y.obj t)) :
    ∃ x : Ray A, (x.map F).Tracks y ∧ x.obj 0 = a := by
  have lifts (t) : ∃ x, ∃ _ : F.obj x ≅ y.obj t, P x ∧ (t = 0 → x = a) := by
    by_cases e : t = 0
    · subst t; exact ⟨a,b.some,p,fun _ => rfl⟩
    obtain ⟨x,p,i⟩ := obj t
    exact ⟨x,i.some,p,fun E => (e E).elim⟩
  choose x i px bx using lifts
  choose f e using fun s => arrow h (px _) (px _) (i _) (i _) (y.seg s)
  refine ⟨⟨x,f,fun s => ?_⟩,⟨⟨i,e⟩⟩,bx 0 rfl⟩
  apply (h (px _) (px _)).1
  apply (cancel_mono (i s.r).hom).mp
  rw [F.map_comp, Category.assoc, e s.R, e s, ← Category.assoc, e s.L,
    Category.assoc, y.half]

variable {G : Graph}

theorem rep (y : G.Rep B) (obj : ∀ i, ∃ x, P x ∧ Nonempty (F.obj x ≅ y.obj i)) :
    ∃ x : G.Rep A, (∀ i, P (x.obj i)) ∧ Nonempty (x.post F ≅ y) := by
  choose x p q using obj
  let i (t) := (q t).some
  choose f e using fun s t (g : G.edge s t) => arrow h (p s) (p t) (i s) (i t) (y.map g)
  exact ⟨⟨x,fun g => f _ _ g⟩,p,⟨Graph.Rep.isoMk i (fun g => e _ _ g)⟩⟩

theorem post {x y : G.Rep A} (p : ∀ i, P (x.obj i)) (q : ∀ i, P (y.obj i)) :
    Function.Bijective ((Graph.Rep.postF F).map (X := x) (Y := y)) := by
  constructor
  · intro f g e
    ext i
    exact (h (p i) (q i)).1 (congrArg (fun f => f.app i) e)
  · intro f
    choose g e using fun i => (h (p i) (q i)).2 (f.app i)
    refine ⟨⟨g,?_⟩,Graph.Rep.hom_ext e⟩
    intro i j b
    apply (h (p i) (q j)).1
    rw [F.map_comp, F.map_comp, e, e]
    exact f.naturality b

end Lift

variable {C : DGCat.{0}} {F : A ⥤ C.Obj} {G : Graph}

/-- A streak carrying generators into generators induces a score
through any functor fully faithful on generators. -/
theorem Streak.score (S : Streak C) (x : G.Rep A)
    (h : ∀ i j, Function.Bijective (F.map (X := x.obj i) (Y := x.obj j)))
    (c : ∀ t i, ∃ j, Nonempty (F.obj (x.obj j) ≅ (S.obj t).ob (F.obj (x.obj i)))) :
    ∃ y : Ray (G.Rep A), (y.post F).Tracks (S.on (x.post F)) ∧ y.obj 0 = x := by
  let P (a) := ∃ i, x.obj i = a
  have hh {a b} : P a → P b → Function.Bijective (F.map (X := a) (Y := b)) := by
    rintro ⟨i,rfl⟩ ⟨j,rfl⟩
    exact h i j
  apply Lift.ray (P := fun w => ∀ i, P (w.obj i)) (F := Graph.Rep.postF F)
    (Lift.post hh) _ _ (fun i => ⟨i,rfl⟩)
    ⟨(x.post F).postIso (eqToIso C.eta_h.symm ≪≫ underlyingIso S.base.some.symm)⟩
  intro t
  apply Lift.rep hh
  intro i
  obtain ⟨j,e⟩ := c t i
  exact ⟨_,⟨j,rfl⟩,e⟩

end Chord
end OAI.NumberTheory.Langlands.LatticeModifications
