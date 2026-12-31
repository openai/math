module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Lantern
public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI
public import OAI.NumberTheory.Langlands.AG.Dormant.Fuel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.ScanFuel

/-! # Fueling the strip lamp -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  {w : Plot i} [ChartedAPI R.k] [GD.FloorAPI R.k]

lemma principal (p : w.Post) (I : QIdeal p.Y.space)
    (h : I.FG) (e : p.Y.gd.KeepsIdeal I) (t : p.pane.Thin I.vanishing) :
    ∃ q : w.Post, ∃ u : Way p q, ∃ s : q.atSite.Q.Receipt,
      s.stamp.supp ⊆ q.atSite.view.cap ∧ q.atSite.Q.v s.d ∈ q.W ∧
        s.ideal.pull q.Y.inc = I.pull u.focus.f := by
  obtain ⟨J,c,b,a,rfl⟩ := (C.battalion.floor p.atSite).lift p.Y I e h
  have d : J.vanishing ⊆ p.D.set := by
    rw [QIdeal.vanishing_pull] at t
    obtain ⟨_,g,n⟩ := t
    intro x hx
    obtain ⟨y,rfl⟩ := p.Y.range.symm.subset (a hx)
    exact g.2 (n hx)
  obtain ⟨j,u,r,l,v⟩ := receipt_now (i:=p.atSite) ⟨b,c⟩
  change C.Site at j
  let f := u.comp p.f
  have m : u.pixel p.D ≤ f.pixel w.d := (u.comp_pixel _ _).ge
  have s : j.Q.extent r.d ⊆ (f.pixel w.d).set := by
    rw [r.extent]
    change r.ideal.vanishing ⊆ _
    rw [l,QIdeal.vanishing_pull]
    exact (Set.preimage_mono d).trans m
  obtain ⟨_,k⟩ := p.reserve
  obtain ⟨g,h⟩ := k.redeem u m r s v
  let q : w.Post := ⟨_,_,g⟩
  refine ⟨q,⟨u,rfl⟩,r,?_,h,?_⟩
  · rw [EStamp.supp,QIdeal.good,compl_compl]
    exact r.extent.symm.subset.trans (s.trans q.cap)
  · exact congrArg (fun V => V.pull q.Y.inc) l


theorem fuel_of [AmpleAPI] (a : C.Haven) : Fuel w.lamp where
  principal (p : w.Post) I h e c t := by
    obtain ⟨q,u,s,_,m,l⟩ := principal p I h e t
    have slot : Fits q.W s.stamp.L := ⟨_,q.W.neg_mem m,s.wt⟩
    exact ⟨_,u.tick,s.stamp.pull q.Y.map,
      cut_principal u.rise c t l (q.seen slot),l⟩
  heat (p : w.Post) M h := by
    obtain ⟨L,b⟩ := p.reserve
    obtain ⟨r,j,f,m,g⟩ := a p.atSite.2 L b.1
    change C.Road p.atSite ⟨r,j⟩ at f
    change Warm f L at g
    let q : w.Post := ⟨_,f.comp p.f,_,b.pull f (f.comp_pixel _ _).ge m⟩
    let u : Way p q := ⟨f,rfl⟩
    obtain ⟨n,t⟩ := g.spans u.y h
    exact ⟨_,u.tick,_,(u.rise.seen (p.seen b.fits)).pow n,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
