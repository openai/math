module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch

/-! # Sharp families

A family of tests (functors with natural transformations shaped by a
graph) is sharp on a pair when it is fully faithful there.
If sharp across the contents of two rows, it is sharp at the row pair.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable {C D : Type} [SmallCategory C] [SmallCategory D] {G : Graph}

structure Sharp (P : G.Rep (C ⥤ D)) (cut : G.Obj → Prop) (X Y : C) : Prop where
  ext (f g : X ⟶ Y) (eq : ∀ i, cut i → (P.obj i).map f = (P.obj i).map g) : f = g
  full (f : ∀ i, cut i → ((P.obj i).obj X ⟶ (P.obj i).obj Y))
    (nat : ∀ {i j} (e : G.edge i j) h k,
      (P.map e).app X ≫ f j k = f i h ≫ (P.map e).app Y) :
    ∃ g, ∀ i h, (P.obj i).map g = f i h

variable {P : G.Rep (C ⥤ D)} {cut : G.Obj → Prop} {X Y : C}

lemma Sharp.iso (xx : Sharp P cut X X) (xy : Sharp P cut X Y)
    (yx : Sharp P cut Y X) (yy : Sharp P cut Y Y)
    (e : ∀ i, cut i → ((P.obj i).obj X ≅ (P.obj i).obj Y))

    (nat : ∀ {i j} (f : G.edge i j) h k,
      (P.map f).app X ≫ (e j k).hom = (e i h).hom ≫ (P.map f).app Y) :
    ∃ g : X ≅ Y, ∀ i h, (P.obj i).map g.hom = (e i h).hom := by
  obtain ⟨f,u⟩ := xy.full (fun i h => (e i h).hom) nat
  obtain ⟨g,v⟩ := yx.full (fun i h => (e i h).inv) (fun p h k => by
    rw [Iso.comp_inv_eq, Category.assoc, nat p h k, Iso.inv_hom_id_assoc])
  refine ⟨⟨f,g,xx.ext _ _ ?_,yy.ext _ _ ?_⟩, u⟩
  · exact fun i h => by rw [Functor.map_comp, u i h, v i h, Iso.hom_inv_id, (P.obj i).map_id]
  · exact fun i h => by rw [Functor.map_comp, v i h, u i h, Iso.inv_hom_id, (P.obj i).map_id]

variable {M : Type}

abbrev sharpen (M : Type) (P : G.Rep (C ⥤ D)) : G.Rep (Row M C ⥤ Row M D) where
  obj i := Row.mapF (P.obj i)
  map e := ⟨fun r => r.move (P.map e), fun _ _ _ =>
    Row.hom_ext _ _ ((P.map e).naturality _) ((P.map e).naturality _)⟩


lemma sharp_row {r q : Row M C} (h : r.Across (Sharp P cut) q) :
    Sharp (sharpen M P) cut r q where
  ext _ _ eq := Row.hom_ext _ _
    (h.1.1.ext _ _ (fun i k => congrArg Row.Hom.src (eq i k)))
    (h.2.2.ext _ _ (fun i k => congrArg Row.Hom.tgt (eq i k)))
  full f n := by
    obtain ⟨x,s⟩ := h.1.1.full (fun i k => (f i k).src)
      (fun e a b => congrArg Row.Hom.src (n e a b))
    obtain ⟨y,t⟩ := h.2.2.full (fun i k => (f i k).tgt)
      (fun e a b => congrArg Row.Hom.tgt (n e a b))
    refine ⟨⟨x,y,fun m => h.1.2.ext _ _ (fun i k => ?_)⟩,
      fun i k => Row.hom_ext _ _ (s i k) (t i k)⟩
    rw [Functor.map_comp, Functor.map_comp, t i k, s i k]
    exact (f i k).comm m

lemma Row.both_two {r q : Row M C} {p : C → Prop} {R : C → C → Prop}
    (g : r.Both p) (h : q.Both p) (f : ∀ X Y, p X → p Y → R X Y) : r.Across R q :=
  ⟨⟨f _ _ g.1 h.1, f _ _ g.1 h.2⟩,
   ⟨f _ _ g.2 h.1, f _ _ g.2 h.2⟩⟩


variable {T : Type} [SmallCategory T]

abbrev quiver (T : Type) [SmallCategory T] : Graph := ⟨T, fun x y => x ⟶ y⟩

abbrev optics (p : T ⥤ C ⥤ D) : (quiver T).Rep (C ⥤ D) where
  obj := p.obj
  map := p.map

variable {W Z R : DGCat.{0}}

def Clear (p : T ⥤ W.Obj ⥤ Z.Obj) (l : Filter T) : Prop :=
  ∀ (cut : T → Prop), (∀ᶠ x in l, cut x) →
    ∀ X Y, (∀ x y, cut x → cut y → Z.NoNeg ((p.obj x).obj X) ((p.obj y).obj Y)) →
      W.NoNeg X Y ∧ Sharp (optics p) cut X Y

attribute [local irreducible] DGCat.instCategoryObj
abbrev tips (g : G.Rep R.Obj) (W : DGCat.{0}) : G.Rep (Enh R W ⥤ W.Obj) where
  obj i := (vert (K := R.bar) W (g.obj i)).h
  map e := ⟨fun F => F.h.map (g.map e), fun _ _ f => ((natH f).naturality (g.map e)).symm⟩

def Keen (g : G.Rep R.Obj) (W : DGCat.{0}) : Prop :=
  ∀ F H : Enh R W,
    (∀ i j, W.NoNeg (F.ob (g.obj i)) (H.ob (g.obj j))) →
      Sharp (tips g W) (fun _ => True) F H

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
