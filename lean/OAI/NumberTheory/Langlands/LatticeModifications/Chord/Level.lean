module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak

/-!
# Point-pair full faithfulness and ray categories
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord
open CategoryTheory DG

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Full faithfulness on one Hom. -/
def Double (F : C ⥤ D) (X Y : C) : Prop :=
  Function.Bijective (F.map : (X ⟶ Y) → _)

namespace Double
variable {F F' : C ⥤ D} {G : D ⥤ E} {X Y : C}

lemma comp (f : Double F X Y) (g : Double G (F.obj X) (F.obj Y)) :
    Double (F ⋙ G) X Y :=
  show Function.Bijective (G.map ∘ F.map) from Function.Bijective.comp g f

lemma liftIso (xx : Double F X X) (xy : Double F X Y)
    (yx : Double F Y X) (yy : Double F Y Y)
    (i : F.obj X ≅ F.obj Y) :
    ∃ j : X ≅ Y, F.map j.hom = i.hom := by
  obtain ⟨f, hf⟩ := xy.2 i.hom
  obtain ⟨g, hg⟩ := yx.2 i.inv
  refine ⟨⟨f, g, xx.1 ?_, yy.1 ?_⟩, hf⟩ <;> simp [hf, hg]

lemma of_iso (h : Double F X Y) (i : F ≅ F') : Double F' X Y := by
  constructor
  · intro f g e
    apply h.1
    rw [← cancel_mono (i.hom.app Y), i.hom.naturality, i.hom.naturality, e]
  · intro g
    obtain ⟨f, e⟩ := h.2 (i.hom.app X ≫ g ≫ i.inv.app Y)
    refine ⟨f, ?_⟩
    rw [← cancel_epi (i.hom.app X), ← i.hom.naturality, e]
    simp

lemma post {K : Graph} {A B : K.Rep C}
    (h : ∀ a b, Double F (A.obj a) (B.obj b)) :
    Double (Graph.Rep.postF F) A B := by
  constructor
  · intro f g e
    exact Graph.Rep.hom_ext fun a =>
      (h a a).1 (congrArg (fun u => u.app a) e)
  · intro g
    choose f hf using fun a => (h a a).2 (g.app a)
    refine ⟨⟨f, fun {i j} e => (h i j).1 ?_⟩, Graph.Rep.hom_ext hf⟩
    rw [F.map_comp, F.map_comp, hf, hf]
    exact g.naturality e

end Double

/-- Lift a quiver representation across a pairwise full functor. -/
lemma rep_lift (F : C ⥤ D) {K : Graph} (B : K.Rep D)
    (X : K.Obj → C) (h : ∀ a b, Double F (X a) (X b))
    (v : ∀ a, F.obj (X a) ≅ B.obj a) :
    ∃ A : K.Rep C, A.obj = X ∧ Nonempty (A.post F ≅ B) := by
  choose f hf using fun i j (e : K.edge i j) =>
    (h i j).2 ((v i).hom ≫ B.map e ≫ (v j).inv)
  refine ⟨⟨X, fun {i j} => f i j⟩, rfl,
    ⟨Graph.Rep.isoMk v fun {i j} e => ?_⟩⟩
  change F.map (f i j e) ≫ _ = _
  rw [hf]
  simp

namespace Ray

variable {X Y Z : Ray C}

/-- Commuting maps at vertices. -/
structure Arrow (X Y : Ray C) where
  app (t) : X.obj t ⟶ Y.obj t
  nat (s) : X.seg s ≫ app s.r = app s.l ≫ Y.seg s

attribute [reassoc] Arrow.nat

lemma Arrow.ext {f g : Arrow X Y} (h : ∀ t, f.app t = g.app t) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category (Ray C) where
  Hom := Arrow
  id _ := ⟨fun _ => 𝟙 _, by simp⟩
  comp f g := ⟨fun t => f.app t ≫ g.app t, fun _ =>
    by rw [f.nat_assoc, g.nat, Category.assoc]⟩
  id_comp _ := Arrow.ext fun _ => Category.id_comp _
  comp_id _ := Arrow.ext fun _ => Category.comp_id _
  assoc _ _ _ := Arrow.ext fun _ => Category.assoc ..

def peek (t : I) : Ray C ⥤ C where
  obj X := X.obj t
  map f := f.app t

def Link.iso (i : Link X Y) : X ≅ Y := by
  refine ⟨⟨fun t => (i.app t).hom, i.nat⟩, ⟨fun t => (i.app t).inv, fun s => ?_⟩,
    Arrow.ext fun t => Iso.hom_inv_id (i.app t), Arrow.ext fun t => Iso.inv_hom_id (i.app t)⟩
  rw [Iso.eq_inv_comp, ← i.nat_assoc]
  simp

lemma tracks_iff : Tracks X Y ↔ Nonempty (X ≅ Y) := by
  constructor
  · rintro ⟨i⟩; exact ⟨i.iso⟩
  · rintro ⟨i⟩
    exact ⟨⟨fun t => (peek t).mapIso i, i.hom.nat⟩⟩

/-- Map rays through a functor. -/
def mapping (F : C ⥤ D) : Ray C ⥤ Ray D where
  obj X := X.map F
  map f := ⟨fun t => F.map (f.app t),
    fun s => (F.map_comp ..).symm.trans ((congrArg _ (f.nat s)).trans (F.map_comp ..))⟩
  map_id _ := Arrow.ext fun _ => F.map_id _
  map_comp _ _ := Arrow.ext fun _ => F.map_comp ..

/-- Swap ray and quiver; constructions inverse by reduction. -/
def inner (G : Graph) : Ray (G.Rep C) ⥤ G.Rep (Ray C) where
  obj X := {
    obj := fun g => X.map (Graph.Rep.atObj g)
    map := fun e => ⟨fun t => (X.obj t).map e,
      fun s => ((X.seg s).naturality e).symm⟩
  }
  map f := {
    app := fun g => ⟨fun t => (f.app t).app g,
      fun s => congrArg (fun h => h.app g) (f.nat s)⟩
    naturality := fun e => Arrow.ext fun t => (f.app t).naturality e
  }

def outer (G : Graph) : G.Rep (Ray C) ⥤ Ray (G.Rep C) where
  obj X := {
    obj := fun t => X.post (peek t)
    seg := fun s => ⟨fun g => (X.obj g).seg s,
      fun e => ((X.map e).nat s).symm⟩
    half := fun s => Graph.Rep.hom_ext fun g => (X.obj g).half s
  }
  map f := {
    app := fun t => (Graph.Rep.postF (peek t)).map f
    nat := fun s => Graph.Rep.hom_ext fun g => (f.app g).nat s
  }

lemma double_outer (G : Graph) (X Y : G.Rep (Ray C)) :
    Double (outer G) X Y :=
  ⟨fun _ _ h => congrArg (inner G).map h, fun f => ⟨(inner G).map f, rfl⟩⟩

end Ray

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
