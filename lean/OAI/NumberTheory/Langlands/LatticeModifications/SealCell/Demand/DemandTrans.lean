module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Demand
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-! # Gluing lifts along transfinite compositions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Demand

open CategoryTheory Limits Category

universe u

variable {C : Type u} [Category.{0} C] {Y : C} (d : Demand Y)

-- Prescribed projection inherited at each stage.
abbrev over {A} (b : A ⟶ Y) := { x : d.obj A // d.p x = b }

variable {J : Type} [LinearOrder J] {F : J ⥤ C} (c : Cocone F) (b : c.pt ⟶ Y)

def sys : Jᵒᵖ ⥤ Type where
  obj i := d.over (c.ι.app i.unop ≫ b)
  map f := ↾fun x => ⟨d.pull (F.map f.unop) x,by rw [w,x.property]; exact c.w_assoc _ _⟩
  map_id i := by
    ext x
    change d.pull (F.map (𝟙 _)) x.val = x.val
    rw [F.map_id,d.id]
  map_comp f g := by
    ext x
    change d.pull (F.map (g.unop ≫ f.unop)) x.val =
      d.pull (F.map g.unop) (d.pull (F.map f.unop) x.val)
    rw [F.map_comp,d.comp]

open Opposite

variable [F.IsWellOrderContinuous]

theorem limit_step (j : J) (hj : Order.IsSuccLimit j)
    (x : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ d.sys c b).sections) :
    ∃ u : (d.sys c b).obj (op j), ∀ (i : J) (hi : i < j),
      (d.sys c b).map (homOfLE hi.le).op u = x.val (op ⟨i,hi⟩) := by
  let hc := F.isColimitOfIsWellOrderContinuous j hj
  obtain ⟨y,hy⟩ := d.glue hc (fun i => (x.val (op i)).val)
    (fun _ _ f => congrArg Subtype.val (x.property f.op))
  have py : d.p y = c.ι.app _ ≫ b := by
    refine hc.hom_ext (fun i => ?_)
    rw [← d.w]
    refine (congrArg d.p (hy i)).trans ?_
    exact (x.val (op i)).property.trans (c.w_assoc (homOfLE i.property.le) _).symm
  exact ⟨⟨y,py⟩,fun i hi => Subtype.ext (hy ⟨i,hi⟩)⟩

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

theorem trans_step (hc : IsColimit c)
    (h : ∀ (j : J), ¬ IsMax j →
      Lifts (F.map (homOfLE (Order.le_succ j))) d (c.ι.app _ ≫ b)) :
    Lifts (c.ι.app ⊥) d b := by
  have step (j : J) (hj : ¬IsMax j) (x : (d.sys c b).obj (op j)) :
      ∃ y, (d.sys c b).map (homOfLE (Order.le_succ j)).op y = x := by
    obtain ⟨y,hy,py⟩ := h j hj x.val (x.property.trans (c.w_assoc _ _).symm)
    exact ⟨⟨y,py⟩,Subtype.ext hy⟩
  choose s hs using step
  choose l hl using d.limit_step c b
  let st : (d.sys c b).WellOrderInductionData := ⟨s,hs,l,hl⟩
  intro a ha
  obtain ⟨x,hx⟩ := st.surjective ⟨a,ha⟩
  obtain ⟨y,hy⟩ := d.glue hc (fun i => (x.val (op i)).val)
    (fun _ _ f => congrArg Subtype.val (x.property f.op))
  refine ⟨y,(hy ⊥).trans (congrArg Subtype.val hx),hc.hom_ext (fun i => ?_)⟩
  refine (d.w _ y).symm.trans ?_
  exact (congrArg d.p (hy i)).trans (x.val (op i)).property

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Demand
