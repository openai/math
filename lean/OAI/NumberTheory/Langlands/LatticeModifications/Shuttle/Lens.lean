module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Rig
public import OAI.NumberTheory.Langlands.DG.Presented

/-!
# Lenses for lifting through a rigid heart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor

variable {I C D : Type} [Category.{0} I] [Category.{0} C] [Category.{0} D]

abbrev act (L : C ⥤ D) (I : Type) [Category.{0} I] := (whiskeringRight I C D).obj L

lemma bij_act (L : C ⥤ D) (X Y : I ⥤ C)
    (B : ∀ i j, Function.Bijective (L.map (X := X.obj i) (Y := Y.obj j))) :
    Function.Bijective ((act L I).map (X := X) (Y := Y)) := by
  constructor
  · intro f g e
    ext i
    exact (B i i).1 (NatTrans.congr_app e i)
  · intro u
    choose f e using fun i => (B i i).2 (u.app i)
    have n {i j} (a : i ⟶ j) : X.map a ≫ f j = f i ≫ Y.map a := by
      apply (B i j).1
      rw [map_comp,map_comp,e,e]
      exact u.naturality a
    exact ⟨⟨f,@n⟩, NatTrans.ext (funext e)⟩

variable {A B : DGCat.{0}}

structure Lens (P : D → Prop) (L : A.Obj ⥤ D) : Prop where
  stays {X Y} (i : X ≅ Y) : P X → P Y
  bij {X Y} : P (L.obj X) → P (L.obj Y) →
    Function.Bijective (L.map (X := X) (Y := Y))
  neg {X Y} : P (L.obj X) → P (L.obj Y) → A.NoNeg X Y

namespace Lens

variable {L : A.Obj ⥤ D} {P : D → Prop} (l : Lens P L)

include l

lemma iso {j : C ⥤ B.Obj} (k : Control B A j)
    {F G : B.Obj ⥤ A.Obj} (f : Rig F) (g : Rig G)
    (u : (j ⋙ F) ⋙ L ≅ (j ⋙ G) ⋙ L)
    (p : ∀ i, P (L.obj ((j ⋙ F).obj i))) :
    Nonempty (F ≅ G) := by
  have q (i) := l.stays (u.app i) (p i)
  obtain ⟨v,e⟩ := (bij_act L _ _ (fun i j => l.bij (p i) (q j))).2 u.hom
  obtain ⟨w,d⟩ := (bij_act L _ _ (fun i j => l.bij (q i) (p j))).2 u.inv
  have h : v ≫ w = 𝟙 _ := by
    apply (bij_act L _ _ (fun i j => l.bij (p i) (p j))).1
    rw [map_comp,CategoryTheory.Functor.map_id,e,d]
    exact u.hom_inv_id
  have h' : w ≫ v = 𝟙 _ := by
    apply (bij_act L _ _ (fun i j => l.bij (q i) (q j))).1
    rw [map_comp,CategoryTheory.Functor.map_id,d,e]
    exact u.inv_hom_id
  obtain ⟨z,_⟩ := f.liftIso g k (fun i j => l.neg (p i) (q j)) ⟨v,w,h,h'⟩
  exact ⟨z⟩

lemma extend [Stable A] [MoritaLaw] [Preadditive C] [Linear ℚ C] [Preadditive D]
    [L.Additive] (X : C ⥤ D) [X.Additive] (p : ∀ i, P (X.obj i))
    (lift : ∀ i, ∃ Y, Nonempty (X.obj i ≅ L.obj Y)) :
    ∃ F : (cpx C ⇉ A).Obj, Nonempty ((cpx.ι C ⋙ F.h) ⋙ L ≅ X) := by
  choose Y h using lift
  let e i := (h i).some
  have q i := l.stays (e i) (p i)
  choose f w using fun i j (a : i ⟶ j) =>
    (l.bij (q i) (q j)).2 ((e i).inv ≫ X.map a ≫ (e j).hom)
  let F : C ⥤ A.Obj :=
    { obj := Y
      map := fun a => f _ _ a
      map_id := fun i => (l.bij (q i) (q i)).1 (by simp [w])
      map_comp := fun a b => (l.bij (q _) (q _)).1 (by simp [w]) }
  let u : X ≅ F ⋙ L := NatIso.ofComponents e (by
    intro i j a
    change X.map a ≫ (e j).hom = (e i).hom ≫ L.map (f _ _ a)
    rw [w, Iso.hom_inv_id_assoc])
  have := additive_of_iso u
  have : F.Additive := ⟨fun {_ _ a b} => (l.bij (q _) (q _)).1 (by
    rw [L.map_add]
    exact (F ⋙ L).map_add)⟩
  obtain ⟨H,n⟩ := cpx.enhance F (fun i j => l.neg (q i) (q j))
  exact ⟨H, by rw [n]; exact ⟨u.symm⟩⟩

lemma pre (F : B.Obj ⥤ A.Obj)
    (bij : ∀ X Y, Function.Bijective (F.map (X := X) (Y := Y)))
    (neg : ∀ X Y, A.NoNeg (F.obj X) (F.obj Y) → B.NoNeg X Y) :
    Lens P (F ⋙ L) where
  stays := l.stays
  bij p q := (l.bij p q).comp (bij _ _)
  neg p q := neg _ _ (l.neg p q)

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
