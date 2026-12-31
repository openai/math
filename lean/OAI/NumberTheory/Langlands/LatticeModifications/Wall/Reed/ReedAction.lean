module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
public import OAI.NumberTheory.Langlands.AG.ColoringSupport

/-! # Equivariant spaces over a finite atlas -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed

open Shape Reframe AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l m : ℕ}
  {X Y : Space R.k} {f : X ⟶ S.atlas l} {g : Y ⟶ S.atlas m}
  (P : (S.gd l).Action f) (Q : (S.gd m).Action g)

/-- The same action in terms of actors. -/
abbrev ofAction : Reed S where
  level := l
  Y := X
  base := f
  act := {
    act := fun a x h => P.act ⟨_,a,h⟩ x rfl
    app_act := fun _ _ _ => rfl
    map_act := fun _ _ _ _ => (P.act_map ..).symm.trans
      (P.act_congr (Arrow.ext (f.naturality ..).symm rfl) rfl)
    act_one := fun x => P.act_id _ x rfl
    act_mul := fun a b x ha hb =>
      P.act_comp ⟨_,b,hb⟩ ⟨_,a,ha⟩ x (P.app_act _ x rfl).symm rfl }
  e := Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => P.app_act ..)

/-- Comparison from the reed action groupoid to the original one. -/
def repeatMap : GD.Map (ofAction P).act.gd P.gd (𝟙 X) where
  arr := {
    app := fun e => ⟨(⟨_,e.actor,e.fits⟩, e.src), rfl⟩
    naturality := by
      intro A B φ e; apply Subtype.ext; apply Prod.ext
      · apply Reframe.Arrow.ext
        · exact f.naturality φ e.src
        · rfl
      · rfl }
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl


instance : IsIso (repeatMap P).arr := (Space.isIso_iff_bijective _).mpr fun _ =>
  ⟨fun _ _ h => Arrow.ext (congrArg (fun v => v.val.2) h) (congrArg (fun v => v.val.1.actor) h),
   fun v => ⟨⟨v.val.2,v.val.1.actor,v.val.1.fits⟩,
    Subtype.ext (Prod.ext (Arrow.ext v.property.symm rfl) rfl)⟩⟩

def mapOfAction {P : (S.gd l).Action f} {Q : (S.gd m).Action g} {i : X ⟶ Y}
    {h : (m : ℕ∞) ≤ l} (e : P.Equivariant Q (S.forgetMap h) i) :
    (ofAction P).Map (ofAction Q) where
  f := i
  eqv := ⟨h,fun _ => rfl, fun a x ha =>
    (e.act ⟨_,a,ha⟩ x rfl).trans (Q.act_congr (Arrow.ext (e.over _).symm rfl) rfl)⟩
  base x := e.over x

abbrev colors (α : Type) := ofAction (colors.action P α)
abbrev palette (α : Type) := ofAction (palette.action P α)
abbrev envelope := palette P Unit

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed

