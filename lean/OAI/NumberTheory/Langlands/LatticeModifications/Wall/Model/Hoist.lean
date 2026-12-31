module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker

/-!
# Arrows at fixed layer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

/-- Fully equivariant arrow at fixed layer and trait. -/
@[ext] structure Hoist (X Y : Model O T) where
  map : X.space ⟶ Y.space
  over : map ≫ Y.map = X.map
  equiv : X.act.Equivariant Y.act map

namespace Hoist

variable {X Y Z : Model O T} (f : X.Hoist Y)

def id (X : Model O T) : X.Hoist X :=
  ⟨𝟙 _, rfl, X.act.equivariant_id⟩

def trans (g : Y.Hoist Z) : X.Hoist Z where
  map := f.map ≫ g.map
  over := by rw [Category.assoc, g.over, f.over]
  equiv := f.equiv.trans g.equiv

def gd : GD.Map X.gd Y.gd f.map :=
  f.equiv.map

def special : Special.Map (.refl O) X.special Y.special where
  map := pb.lift (X.spIncl ≫ f.map) X.special.map
    (by rw [Category.assoc, f.over]; exact pb.condition ..)
  over := rfl
  equivariant := Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ =>
    Subtype.ext (Prod.ext (f.equiv.act ..) rfl))

def modelMap : X.Map Y :=
  ⟨.refl O, f.map, f.over, f.special, rfl⟩

def farmMap : X.farm.Map Y.farm :=
  f.modelMap.farmMap f.equiv

lemma gd_id : (id X).gd = GD.refl X.gd :=
  Reframe.Equivariant.gd_refl _

lemma gd_trans (g : Y.Hoist Z) : (f.trans g).gd = f.gd.trans g.gd :=
  f.equiv.gd_trans g.equiv

lemma farmMap_id : (id X).farmMap = .refl X.farm :=
  Map.farmMap_refl

lemma farmMap_trans (g : Y.Hoist Z) : (f.trans g).farmMap = f.farmMap.trans g.farmMap :=
  f.modelMap.farmMap_trans g.modelMap f.equiv g.equiv

lemma square : IsPullback X.spIncl f.special.map f.map Y.spIncl := by
  have sq : IsPullback Y.spIncl Y.special.map Y.map O.spIncl := pb.isPullback ..
  refine .of_bot ?_ rfl sq
  rw [f.over]
  exact pb.isPullback ..

end Hoist

def extend (Y : Model O T) (B : Stage Y.act) : Model O T := Y.comp B

def down (Y : Model O T) (B : Stage Y.act) : (Y.extend B).Hoist Y :=
  ⟨B.map, rfl, B.equivariant⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
