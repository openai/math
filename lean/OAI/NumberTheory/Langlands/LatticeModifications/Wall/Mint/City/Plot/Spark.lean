module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot.Oil
public import OAI.NumberTheory.Langlands.AG.EStamp.EDiv
import OAI.NumberTheory.Langlands.AG.WK.KoszEqual

/-! # Lighting up global chip expressions from local intervals -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}

  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  {w : Plot i} [ChartedAPI R.k]

lemma pool_line (p : w.Post) (h : p.pane.Full) {L} (a : Seen p.pane L) :
    Chip p.W p.Y (WK.enlarge h (WK.LE L)) := by
  obtain ⟨M,r,⟨e⟩⟩ := p.lift a
  rw [WK.LE_iso _ _ e]
  exact .line _ r

variable [StampAPI]

lemma pool_slice (p : w.Post) {s} (c : Cut p.pane s) {L} (a : Seen p.pane L)
    (t : p.atSite.Q.Receipt) (d : t.stamp.supp ⊆ p.atSite.view.cap)
    (e : p.atSite.Q.v t.d ∈ p.W) (f : t.ideal.pull p.Y.inc = s.ideal) :
    Chip p.W p.Y (WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s c.sub)) := by
  have h : s.stamp.Air p.pane.gd := by
    obtain ⟨_,m,l⟩ := c.thin
    refine ⟨p.pane.floor.chart,p.pane.floor.airy, (p.pane.thin m).mono ?_,s.invariant⟩
    rw [← compl_compl s.stamp.ideal.good]
    exact Set.compl_subset_compl.mpr l
  have g : (t.stamp.pull p.Y.map).Same s := ⟨_,EStamp.iso_hom (t:=t.stamp.pull p.Y.map) h f⟩
  obtain ⟨M,r,⟨z⟩⟩ := p.lift a
  rw [WK.LE_iso _ _ z, ← WK.koszE_same g ((p.atSite.near p.Y).slice d)]
  exact .slice t d e r

variable [Finite σ] [GD.FloorAPI R.k]

lemma reach_slice (p : w.Post) {s} (c : Cut p.pane s) {L} (a : Seen p.pane L) :
    w.dawn.reaches p.now (WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s c.sub)) := by
  have b : p.pane.Thin s.ideal.vanishing := by
    simpa [EStamp.supp,QIdeal.good] using c.thin
  obtain ⟨q,u,t,d,e,f⟩ := principal p _ s.stamp.fg s.invariant b
  refine ⟨_,u.tick,?_⟩
  change Chip _ _ (u.focus.kPull (WK.mul _ _ _))
  rw [Node.Map.kPull_slice]
  exact pool_slice q (c.pull u.rise) (u.rise.seen a) t d e f

theorem spark : w.dawn.Breaks where
  line (p : w.Post) h L a (q : w.Post) t := by
    obtain ⟨u,rfl⟩ := via t
    refine Next.now ?_
    rw [k_refl]
    change Chip _ _ (u.focus.kPull _)
    erw [Node.Map.kPull_line]
    exact pool_line q _ (u.rise.seen a)
  slice (p : w.Post) s c L a (q : w.Post) t := by
    obtain ⟨u,rfl⟩ := via t
    change w.dawn.reaches _ (u.focus.kPull _)
    rw [Node.Map.kPull_slice]
    exact reach_slice q (c.pull u.rise) (u.rise.seen a)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
