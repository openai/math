module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Dot
public import OAI.NumberTheory.Langlands.AG.Dormant.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Warmth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Append

/-! # Fueling the small-scale detection clock -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  [GD.FloorAPI R.k]
  {b : Prop} (n : ℕ)


lemma cut_principal {k : Type} [Field k] {X Y : Pane k} (u : Rise X Y)
    {I : QIdeal X.space} (c : I.vanishing ⊆ X.cap) (h : X.Thin I.vanishing)
    {s : EStamp Y.gd} (e : s.ideal = I.pull u.f) (a : Seen Y s.L) : Cut Y s := by
  refine ⟨a,?_,?_⟩ <;>
    rw [EStamp.supp,QIdeal.good,compl_compl,e,QIdeal.vanishing_pull]
  · exact (Set.preimage_mono c).trans u.cap
  · exact h.pull u.toArrow

lemma kindle [ChartDimAPI R.k] : Kindle (C.scan b n) where
  principal (d : C.Dot b) I h e c w := by
    obtain ⟨j,f,r,_,v⟩ := (later_lift d.z I e h).some
    obtain ⟨t,a,g⟩ := d.h.step f
    let u := d.tick n f a g
    let s := r.stamp.pull t.map
    have k : s.ideal = I.pull u.f := v a
    exact ⟨_,u,s,cut_principal u.toRise c w k ⟨_,receipt_value r⟩,k⟩

theorem hearth [AmpleAPI] [ChartDimAPI R.k] (h : C.Sheltered) :
    Hearth (C.scan b n) := by
  let := kindle (C:=C) (b:=b) n
  constructor
  intro d M w
  change C.Dot b at d
  obtain ⟨L,⟨x,e⟩,j,f,r⟩ := h d.i
  have a : Seen (d.pane n) (L.pull d.z.map) :=
    ⟨x,(congrArg (EPicR.pull d.z.map) e).trans (EPicR.pull_cls ..)⟩
  obtain ⟨t,c,g⟩ := d.h.step f
  let u := d.tick n f c g
  refine ⟨_,u,?_⟩
  change Stoke ((d.go f c g).pane n) _ (ptMap t.inc ⁻¹' j.view.cap)
  generalize j.view.cap = s at *
  induction r with
  | empty => exact .empty
  | union _ _ v y => exact v.union y
  | @nook z k =>
    obtain ⟨p,_,v⟩ := k.spans c w
    let z' := z.pull t.map
    exact .part z'.closed z'.stable ((u.seen a).pow p) v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
