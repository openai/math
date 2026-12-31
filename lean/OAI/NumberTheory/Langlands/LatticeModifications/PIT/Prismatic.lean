module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Score.Pooler
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
Illumination and lit ink
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
variable {a b : Batch M.N}

/-- Selection palette. Issued at a year's words. -/
structure Inks (M : Machine I) where
  hue : I → Type
  pop : ∀ i, Nonempty (hue i)
  shade : ∀ i, hue i → Tokens
  pigment : ∀ i c, EntryCoin M i (shade i c)
  issued : ∀ i, hue i → Prop

namespace Inks

/-- Tape coated in ink; marker mass bounded uniformly, markers
shared on both sides (along individual entries). -/
def Paints (s : Station I) (w : Inks M) (f : Tape M a b) :=
  ∃ t : ℝ, ∀ᶠ i in s.U.f,
    ∃ (J : Type) (_ : Fintype J) (A B : J → Tokens)
      (m : J → Marker) (X : J → M.N i)
      (l : Dial M i (a i) A X) (r : Dial M i (b i) B X)
      (c : J → w.hue i),
      l.Ink r (fun j => w.pigment i (c j)) (f.val i) ∧
      (∀ j, w.issued i (c j) ∧
        (s.K i).Marked (A j) (m j) ∧ (s.K i).Marked (B j) (m j) ∧
        (m j).slots = s.F.slots ∧ s.Gate (m j)) ∧
      ∑ j, (M.bench i).rank (X j) * (s.s i).unit (m j) ≤ t

structure Color (w : Inks M) (i) where
  A : Tokens
  c : w.hue i
  m : Marker

variable {w : Inks M} {i : I}

def Color.B (k : Color w i) := k.A ∪ w.shade i k.c

structure Sample (s : Station I) (a b : Batch M.N) (k : Color w i) : Prop where
  left : ∃ j, word ((a i).term j) = k.A
  right : ∃ j, word ((b i).term j) = k.B
  issued : w.issued i k.c
  fits : Disjoint k.A (w.shade i k.c)
  marked : (s.K i).Marked k.A k.m
  marked' : (s.K i).Marked k.B k.m
  slots : k.m.slots = s.F.slots
  gate : s.Gate k.m

theorem Sample.before {k : Color w i} (u : Sample s a b k) :
    (s.K i).Before (w.shade i k.c) k.m.word :=
  fun _ h => u.marked'.before _ (Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ h, fun g =>
      Finset.disjoint_left.mp u.fits (u.marked.subset g) h⟩)

abbrev Brush (w : Inks M) := ∀ i, w.hue i

abbrev costWord (w : Inks M) (c : Brush w) i := w.shade i (c i)
abbrev coin (w : Inks M) (c : Brush w) : Coins M (w.costWord c) :=
  fun i => w.pigment i (c i)

structure AllowedBrush (s : Station I) (w : Inks M) (c : Brush w) : Prop where
  issued : ∀ᶠ i in s.U.f, w.issued i (c i)
  allowed : Allowed s.U s.K s.F (w.costWord c)
  spare : RoleSpare s.U (w.costWord c)

variable {x : Qty}

theorem Swatch (adj : s.Adjusted)
    (ha : Swarm s x a) (hb : Allowed s.U s.K s.F b.use) (hs : RoleSpare s.U b.use)
    (k : ∀ i, Color w i) (u : ∀ᶠ i in s.U.f, Sample s a b (k i)) :
    Mark s x (fun i => (k i).A) (fun i => (k i).m) ∧
    RoleSpare s.U (fun i => (k i).A) ∧
    AllowedBrush s w (fun i => (k i).c) ∧
    Fits s (fun i => (k i).A) (fun i => (k i).m) (w.costWord fun i => (k i).c) := by
  have sub : ∀ᶠ i in s.U.f, (k i).A ⊆ a.use i := by
    filter_upwards [u] with i v
    obtain ⟨j,e⟩ := v.left
    rw [← e]
    exact a.subset_use ..
  have sub' : ∀ᶠ i in s.U.f, w.shade i (k i).c ⊆ b.use i := by
    filter_upwards [u] with i v
    obtain ⟨j,e⟩ := v.right
    apply Finset.Subset.trans (show w.shade i (k i).c ⊆ (k i).B from
      Finset.subset_union_right)
    rw [← e]; exact b.subset_use ..
  have sp := ha.spare.mono sub
  obtain ⟨_,wid,z⟩ := ha.width
  refine ⟨⟨ha.white,wid.congr_width ?_,ha.allowed.mono sub,
      u.mono fun _ i => ⟨i.marked,i.slots⟩,u.mono fun _ i => i.gate,adj.trim _ sp⟩,
    sp,⟨u.mono fun _ i => i.issued,hb.mono sub',hs.mono sub'⟩,
    ⟨u.mono fun _ i => i.fits,u.mono fun _ i => i.before⟩⟩
  filter_upwards [u,z] with i v z
  obtain ⟨j,e⟩ := v.left
  rw [← e]; exact (z j).2.symm

end Inks

namespace Dial

variable {i : I} {J : Type} [Fintype J] {A B : J → Tokens} {X : J → M.N i}
variable {a b : Pkt (M.N i) Grade} {f : Mat (M.R i) (M.bench i).A a b}
variable {l : Dial M i a A X} {r : Dial M i b B X}
variable {g : ∀ j, (M.bench i).Arr (M.V i (A j)) (M.V i (B j))}

theorem Diagonal.mix_damage (d : l.Diagonal r f g)
    {p : Lamp (M.bench i)} (hp : p.Full) :
    p.damage (M.fire i f) =
      ∑ j, p.damage (g j) * (M.bench i).rank (X j) := by
  obtain ⟨q⟩ := hp.runs
  simp only [Lamp.damage,add_mul,Finset.sum_add_distrib]
  refine congrArg₂ (· + ·)
    ((p.film.iso (d.arrow q).ker.obj_iso.some).symm.trans (hp.mix_ν ..))
    ((p.film.iso (d.arrow q).range.quot_iso.some).symm.trans (hp.mix_ν ..))

theorem Diagonal.mix_fill (d : l.Diagonal r f g) (hp : (p i).Full)
    (P Q : Plate p) (s t) :
    (p i).gap (Q.packet i b t)
      (((p i).eye.map (M.fire i f)).push (P.packet i a s)) =
      ∑ j, (p i).gap (Q.signed i (B j) (t (r.idx j)))
        (((p i).eye.map (g j)).push (P.signed i (A j) (s (l.idx j)))) *
          (M.bench i).rank (X j) := by
  obtain ⟨w⟩ := hp.runs
  exact hp.mix_gap (r.seam_cut w hp.bright ..)
    ((d.arrow w).push (l.seam_cut w hp.bright ..))

end Dial

namespace Inks

variable {w : Inks M} {f : Tape M a b}

instance (w : Inks M) (i) : Nonempty (Color w i) :=
  (w.pop i).elim fun c => ⟨⟨∅,c,Classical.ofNonempty⟩⟩

abbrev Color.entry {i} (k : Color w i) :=
  put M i k.A (w.shade i k.c) k.B (w.pigment i k.c)

theorem Paints.samples (h : Paints s w f) :
    ∃ t : ℝ, ∀ᶠ i in s.U.f,
      ∃ (J : Type) (_ : Fintype J) (k : J → Color w i) (X : J → M.N i)
        (l : Dial M i (a i) (fun j => (k j).A) X)
        (r : Dial M i (b i) (fun j => (k j).B) X),
        l.Diagonal r (f.val i) (fun j => (k j).entry) ∧
        (∀ j, Sample s a b (k j)) ∧
        ∑ j, (M.bench i).rank (X j) * (s.s i).unit (k j).m ≤ t := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  filter_upwards [h] with i ⟨J,fJ,A,B,m,X,l,r,c,u,v,z⟩
  let k (j) : Color w i := ⟨A j,c j,m j⟩
  have e : B = fun j => (k j).B :=
    funext fun j => (deg_cat (u.writes.gain j)).eq.symm
  subst B
  refine ⟨J,fJ,k,X,l,r,u.diagonal,fun j => ?_,z⟩
  obtain ⟨v,x,y,b,g⟩ := v j
  exact ⟨⟨_,l.wd j⟩,⟨_,r.wd j⟩,v,(deg_cat (u.writes.gain j)).disj,x,y,b,g⟩

variable {x y : Qty}
variable (adj : s.Adjusted) (full : ∀ i, (p i).Full)
variable (ha : Swarm s x a) (hb : Swarm s y b)
include adj full ha hb

theorem Paints.neutral
    (h : Paints s w f)
    (patrol : ∀ c, AllowedBrush s w c →
      Patrol s (RoleSpare s.U) p (w.coin c)) :
    f.Neutral s p := by
  have u : Score.Tiny s.U (Color w) (fun _ => Sample s a b)
      (fun i k => (p i).damage k.entry) (fun i k => (s.s i).unit k.m) := by
    refine Score.Tiny.of_pick (fun _ => inferInstance) (fun _ _ => Scale.unit_pos ..) ?_
    intro k z
    obtain ⟨m,sp,g,v⟩ := Swatch adj ha hb.allowed hb.spare k z
    obtain ⟨e,d⟩ := patrol _ g _ _ m sp v
    rw [← zero_add (0 : ℝ)]
    exact (Tendsto.add e d).congr fun _ => (add_div ..).symm
  rw [Tape.neutral_damage]
  obtain ⟨cap,h⟩ := h.samples
  refine u.total (fun i => (p i).damage_nonneg _) cap ?_
  filter_upwards [h] with i ⟨J,fJ,k,X,l,r,d,v,z⟩
  exact Score.Use.of_sum k (fun _ => Bench.rank_nonneg ..) v z (d.mix_damage (full i)).le

theorem Paints.fills
    (h : Paints s w f)
    {P : Plate p}
    (cover : ∀ c, AllowedBrush s w c → Covered s x P (w.coin c)) :
    f.Fills s P P := by
  have : ∀ i, Nonempty (Slip M i) := fun i => ⟨⟨∅,∅,0⟩⟩
  have u : Score.Tiny s.U (fun i => Color w i × Slip M i × Slip M i)
      (fun i k => Sample s a b k.1 ∧ k.2.1.Valid k.1.A ∧ k.2.2.Valid k.1.B)
      (fun i k => (p i).gap (P.signed i k.1.B k.2.2)
        (((p i).eye.map k.1.entry).push (P.signed i k.1.A k.2.1)))
      (fun i k => (s.s i).unit k.1.m) := by
    refine Score.Tiny.of_pick (fun _ => inferInstance) (fun _ _ => Scale.unit_pos ..) ?_
    intro k z
    obtain ⟨m,sp,g,v⟩ := Swatch adj ha hb.allowed hb.spare
      (fun i => (k i).1) (z.mono fun _ => And.left)
    exact cover _ g _ _ m sp v _ _ (z.mono fun _ h => h.2.1) (z.mono fun _ h => h.2.2)
  obtain ⟨cap,h⟩ := h.samples
  intro r₁ r₂ e₁ e₂
  refine u.total (fun i => (p i).ν_nonneg _) cap ?_
  filter_upwards [h,e₁,e₂] with i ⟨J,fJ,k,X,l,r,d,v,z⟩ e₁ e₂
  refine Score.Use.of_sum (fun j => (k j,r₁ i (l.idx j),r₂ i (r.idx j)))
    (fun _ => Bench.rank_nonneg ..) (fun j => ?_) z
    (d.mix_fill (full i) P P (r₁ i) (r₂ i)).le
  exact ⟨v j, (l.wd j) ▸ e₁ _, (r.wd j) ▸ e₂ _⟩

end Inks

@[instance_reducible]
def Inks.mono {D} (g : Coins M D) : Inks M where
  hue _ := Unit
  pop _ := inferInstance
  shade i _ := D i
  pigment i _ := g i
  issued _ _ := True

/-- Annual tape uniformly painted. -/
abbrev LitInk (s : Station I) {D} (g : Coins M D) (f : Tape M a b) :=
  Inks.Paints s (.mono g) f

theorem LitInk.neutral {x y} {D} {g : Coins M D} {f : Tape M a b}
    (h : LitInk s g f) (adj : s.Adjusted) (full : ∀ i, (p i).Full)
    (ha : Swarm s x a) (hb : Swarm s y b)
    (patrol : Patrol s (RoleSpare s.U) p g) :
    f.Neutral s p :=
  Inks.Paints.neutral adj full ha hb h (fun _ _ => patrol)

theorem LitInk.fills {x y} {D} {g : Coins M D} {f : Tape M a b}
    (h : LitInk s g f) (adj : s.Adjusted) (full : ∀ i, (p i).Full)
    (ha : Swarm s x a) (hb : Swarm s y b)
    {P : Plate p} (cover : Covered s x P g) :
    f.Fills s P P :=
  Inks.Paints.fills adj full ha hb h (fun _ _ => cover)

@[instance_reducible]
def Inks.zeroPalette (M : Machine I) : Inks M where
  hue i := (D : Tokens) × EntryCoin M i D
  pop _ := ⟨⟨∅,0⟩⟩
  shade _ c := c.1
  pigment _ c := c.2
  issued i c := Mint M i c.1 c.2 ∧ c.1.width = 0

theorem Illuminated.paints {f : Tape M a b} (h : Illuminated s f) :
    Inks.Paints s (.zeroPalette M) f := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,?_⟩
  filter_upwards [h] with i ⟨J,n,A,B,D,m,X,l,r,v,d,p,b⟩
  refine ⟨J,n,A,B,m,X,l,r,(fun j => ⟨D j,v j⟩),d,fun j => ?_,b⟩
  obtain ⟨p,w,h⟩ := p j
  refine ⟨⟨p,?_⟩,h⟩
  have cat := deg_cat (d.writes.gain j)
  rw [← cat.eq,Tokens.width_union cat.disj] at w
  exact (add_eq_left.mp w.symm)

theorem Inks.AllowedBrush.credit {c} (h : Inks.AllowedBrush s (.zeroPalette M) c) :
    Credit s ((Inks.zeroPalette M).coin c) :=
  ⟨h.allowed,h.spare,h.issued.mono fun _ => And.right,h.issued.mono fun _ => And.left⟩

theorem Vacant.patrolAt {D} {g : Coins M D} (v : Vacant s p g) (scope) :
    Patrol s scope p g :=
  fun _ _ h _ => v.kick_mark h

theorem brightGild : Illumination where
  gild h ha hb f :=
    ⟨f.paints.neutral h.toAdjusted h.full ha hb fun _ c =>
       (h.clears _ c.credit).patrolAt _,
     fun _ hp => f.paints.fills h.toAdjusted h.full ha hb fun _ c => hp.covers _ c.credit⟩

theorem CoMarked.illuminated {x} {f : Tape M a b} (h : CoMarked s x a b)
    (g : ∀ᶠ i in s.U.f, Gild M i (f.val i)) :
    Illuminated s f := by
  obtain ⟨y,m,_,e,c,d⟩ := h.same
  refine ⟨c,?_⟩
  filter_upwards [g,e,d] with i ⟨A,B,D,X,l,r,v,z,w⟩ ⟨a,b,t⟩ d
  refine ⟨_,inferInstance,A,B,D,fun _ => m i,X,l,r,v,w,fun j => ?_,?_⟩
  · rw [← l.wd,← r.wd]
    exact ⟨z j,(a _).2.2.trans (b _).2.2.symm,(a _).2.1,(b _).2.1,t⟩
  · rw [← Finset.sum_mul]
    apply le_trans _ d
    refine le_of_eq (congrArg (· * s.unit m i) ?_)
    exact Fintype.sum_equiv l.idx _ _
      (fun j => (M.bench i).rank_eq ((M.bench i).F.iso (l.pos j).aux))

theorem Ward.coGild {D ι : Type} [AddCommGroup D] {d : Duplex p D} {h : Heading D ι} {B}
    (v : Ward s d h B)
    {x} (f : Tape M a b) (w : CoMarked s x a b)
    (g : ∀ᶠ i in s.U.f, Gild M i (f.val i)) :
    f.Neutral s p ∧ ∀ r, d.zone x r → ∀ k, f.Fills s (d.cut r k) (d.cut r k) := by
  obtain ⟨a,b⟩ := brightGild.gild v.toAnchor w.left w.right (w.illuminated g)
  exact ⟨a,fun _ z _ => b _ (v.protect z _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
