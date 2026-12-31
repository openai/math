module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Coiler.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack

/-! # Reification of coils preserves additivity -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Coiler.Sound
open _root_.CategoryTheory Rees

variable {S X Y C D : Type} [SmallCategory S] [SmallCategory X] [SmallCategory Y]
  [SmallCategory C] [SmallCategory D] [Preadditive S] [Preadditive X] [Preadditive Y]
  [Preadditive C] [Preadditive D] {d : S → X → Prop} (e : S → Y → Prop)
variable {u : Coiler d C} (h : u.Sound)

lemma multi (F : C ⥤ Y ⥤ D) [F.Additive] [∀ c, (F.obj c).Additive] :
    Trip.Multi (Pad.asPad (fun a : Pad d => e a.s) F h.functor) where
  addS x y := ⟨by
    intro a b f g
    let A : Pad d := ⟨_,x,a.ok.1⟩
    let B : Pad d := ⟨_,x,b.ok.1⟩
    refine (congrArg
      (fun t : u.obj A ⟶ u.obj B => (F.map t).app y ≫ (F.obj (u.obj B)).map (𝟙 y))
      (h.arrow_addS A B f g (𝟙 _))).trans ?_
    rw [F.map_add, NatTrans.app_add, Preadditive.add_comp]; rfl⟩
  addX t := ⟨by
    intro a b f g
    let A : Pad d := ⟨t.s, _, a.ok⟩
    let B : Pad d := ⟨t.s, _, b.ok⟩
    refine (congrArg
      (fun z : u.obj A ⟶ u.obj B => (F.map z).app t.x ≫ (F.obj (u.obj B)).map (𝟙 _))
      (h.arrow_addX A B (𝟙 _) f g)).trans ?_
    rw [F.map_add, NatTrans.app_add, Preadditive.add_comp]; rfl⟩
  addY t := ⟨by
    intro a b f g
    exact (congrArg (fun z => (F.map (h.functor.map (𝟙 t))).app a.val ≫ z)
      ((F.obj (u.obj t)).map_add (f := f) (g := g))).trans (Preadditive.comp_add ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Coiler.Sound
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open _root_.CategoryTheory Rees DG

variable {S : Type} [SmallCategory S]
variable (r : Rack S) (D : DGCat.{0})

lemma strand [Preadditive S] {u : Coiler r.x.d (Diag r.y.K D)} (h : u.Sound) :
    Trip.Multi ((r.reify D).obj h.functor) :=
  h.multi r.y.d (r.y.curtain.view D)

lemma rotating (f : Pad r.x.d ⥤ Diag r.y.K D)
    {a b : r.trip} (k : a ⟶ b) (w) (e : f.map k.s = w) :
    ((r.reify D).obj f).map k = doubleStep (r.y.curtain.view D) w k.x := by
  subst w; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
