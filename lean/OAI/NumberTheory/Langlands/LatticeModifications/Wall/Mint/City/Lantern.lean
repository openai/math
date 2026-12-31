module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Reserve
public import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
public import OAI.NumberTheory.Langlands.AG.Dormant.Dawn

/-!
# The strip clock

Goal: generate a K class cheaply on pixel z, except near boundary d.
Through refinement keep working on the strip: the closure away
from the (preimage of the) boundary. Wallet pays fees supported
over the boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

lemma Road.focus_congr [C.Flourishes] {f g : C.Road i j} (e : f = g)
    {z t} (a : t ≤ f.pixel z) (b : t ≤ g.pixel z) :
    f.focus a = g.focus b := by cases e; rfl

structure Plot (i : C.Site) where
  meter : Prop
  z : i.Q.Pixel
  d : i.Q.Pixel
  sub : d ≤ i.cap

namespace Plot

open Dormant

variable (w : Plot i)

structure Post where
  atSite : C.Site
  f : C.Road i atSite
  reserve : ∃ L, Reserve w.meter atSite (f.pixel w.d) L

namespace Post
variable {w} (p : w.Post)

abbrev D := p.f.pixel w.d
abbrev Z := p.f.pixel w.z
abbrev W := purse w.meter p.atSite p.D

variable [C.Flourishes]

lemma cap : p.D ≤ p.atSite.cap :=
  (Set.preimage_mono w.sub).trans p.f.eye.sub

abbrev Y := (C.battalion.floor p.atSite).strip p.Z p.D

lemma le : p.Y ≤ p.Z := (C.battalion.floor p.atSite).strip_le ..

abbrev base := p.f.focus p.le

abbrev cut := ptMap p.Y.inc ⁻¹' p.D.set

variable [ChartedAPI R.k]

@[instance_reducible] def pane : Pane R.k where
  space := p.Y.space
  gd := p.Y.gd
  floor := (C.battalion.floor p.atSite).pixel _
  cap := (p.atSite.spot p.Y).cap
  closed := (p.atSite.spot p.Y).closed
  stable := (p.atSite.spot p.Y).stable
  Haze t := IsClosed t ∧ t ⊆ p.cut
  empty := ⟨isClosed_empty,Set.empty_subset _⟩
  hazy h := h.1
  union h g := ⟨h.1.union g.1, Set.union_subset h.2 g.2⟩
  thin h := ((C.battalion.floor p.atSite).strip_dense p.Z p.D).mono (Set.compl_subset_compl.mpr h.2)
  measured := (stampSet p.W).map (EPic.pull p.Y.map)
  V := ℚ
  price _ := 0

lemma haze : p.pane.Haze p.cut :=
  ⟨p.D.closed.preimage (continuous_ptMap _),Set.Subset.rfl⟩

lemma seen {L} (h : Fits p.W L) : Seen p.pane (L.pull p.Y.map) := ⟨_,h,rfl⟩

lemma lift {L} (h : Seen p.pane L) :
    ∃ M, Fits p.W M ∧ Nonempty (L.sheaf ≅ (M.pull p.Y.map).sheaf) := by
  obtain ⟨x,a,e⟩ := h
  induction x using EPic.inductionOn with
  | cls M => exact ⟨M,a,(ELine.cls_eq_iff ..).mp e.symm⟩

end Post

variable {w} [C.Flourishes]

structure Way (p q : w.Post) where
  g : C.Road p.atSite q.atSite
  onward : q.f = g.comp p.f

variable {p q r : w.Post}
namespace Way

def refl (p : w.Post) : Way p p := ⟨.id _,rfl⟩

variable (u : Way p q)

def follow (v : Way q r) : Way p r :=
  ⟨v.g.comp u.g, by rw [v.onward,u.onward]; rfl⟩

lemma d : q.D = u.g.pixel p.D := by
  unfold Post.D; rw [u.onward,Battalion.Move.comp_pixel]

lemma z : q.Z = u.g.pixel p.Z := by
  unfold Post.Z; rw [u.onward,Battalion.Move.comp_pixel]

lemma y : q.Y ≤ u.g.pixel p.Y := by
  refine closure_minimal ?_ (u.g.pixel p.Y).closed
  rw [u.d,u.z]
  exact fun _ h => subset_closure h

abbrev focus := u.g.focus u.y

lemma base : q.base = u.focus.trans p.base := by
  trans Road.focus (u.g.comp p.f) (by rw [← u.onward]; exact q.le)
  · exact Road.focus_congr u.onward ..
  rfl

lemma pay [Finite σ] : Pays u.g p.W q.W := u.g.purse_pays u.d.ge

lemma cut : ptMap u.focus.f ⁻¹' p.cut = q.cut := by
  ext x
  simp only [Post.cut,Set.mem_preimage]
  rw [← ptMap_comp,u.d]
  change ptMap (q.Y.inc ≫ u.g.ref.sp) x ∈ _ ↔ _
  rw [ptMap_comp]; rfl

variable [ChartedAPI R.k] [Finite σ]

def rise : Rise p.pane q.pane where
  f := u.focus.f
  gd := u.focus.map
  cap := u.focus.sub
  haze h := ⟨h.1.preimage (continuous_ptMap _), (Set.preimage_mono h.2).trans u.cut.le⟩
  push := .id
  pay _ := rfl
  seen h :=
    let ⟨_,a,⟨e⟩⟩ := p.lift h
    (q.seen (a.pull u.pay)).iso ((EQC.pull u.focus.map).mapIso e.symm)

end Way

variable [ChartedAPI R.k] [Finite σ]

def viaSet (p q : w.Post) : Set (Rise p.pane q.pane) :=
  Set.range (fun u : Way p q => u.rise)

@[instance_reducible] def lamp (w : Plot i) : Clock R.k where
  I := w.Post
  pane p := p.pane
  ticks := viaSet
  refl p := ⟨Way.refl p,rfl⟩
  comp := by
    rintro _ _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u.follow v,rfl⟩

abbrev Post.now (p : w.Post) : w.lamp.I := p

def Way.tick (u : Way p q) : Tick p.now q.now := ⟨_,u,rfl⟩

lemma via (t : Tick p.now q.now) : ∃ u : Way p q, t = u.tick := by
  obtain ⟨_,u,rfl⟩ := t; exact ⟨u,rfl⟩

def dawn (w : Plot i) : Dawn w.lamp where
  light (p : w.Post) := chips p.W p.Y
  rises t _ h := by
    obtain ⟨u,rfl⟩ := via t
    exact Chip.pull h u.pay u.y

end Plot
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
