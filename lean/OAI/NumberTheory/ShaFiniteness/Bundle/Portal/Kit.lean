module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Kit
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Cap
public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Faces
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-!
# The generating kit for the horizontal limit

On each label we maximize degree over lifts, and normalize on the zero cut.
Two-cut rebate for the designated arrows transfers by cancellation
(`BundleFam.relax_grade`) and by reading defects on windows.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC
open StagePortal Tower

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

variable {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}

namespace PortalFrame

variable {P : PortalFrame s W C M}

/-- Generating label. -/
structure Ticket (P : PortalFrame s W C M) (F : Contour C M) where
  A : BundleFam W
  c : P.cold.Link A.obj F.obj
  h : ∀ v, (P.swing v).TLink (A.loc v) (F.loc v)
  ready : P.Ready A F c h

namespace Ticket

variable {F G : Contour C M} (l : P.Ticket F) (m : P.Ticket G)

def Arrow (f : F.obj ⟶ₒ G.obj) (g : ∀ v, F.loc v ⟶ₜ G.loc v) : Prop :=
  ∃ a : l.A.obj.Arrow m.A.obj, ∃ b : ∀ v, (l.A.loc v).Arrow (m.A.loc v),
    l.c.map m.c a = f ∧
    (∀ v, (l.h v).Maps (m.h v) (b v) (g v)) ∧
    (∀ i, (l.A i).Integral (m.A i) (a i)) ∧
    (∀ i v, (l.A i).Spec (m.A i) (a i) v (b v i))

def d := Relax.deg (l.A.Cap l.c)

section
variable [∀ i, (W i).Sound] [C.Full] [∀ v, (H v).Full]

@[implicit_reducible]
def prod : Ink P.Ticket (F.obj ×ₒ G.obj) (fun v => F.loc v ×ₜ G.loc v)
    (fun v => (F.base v).prod (G.base v)) :=
  let e := contour (l.ready.fits.prod m.ready.fits)
    (l.c.prod m.c) (fun v => (l.h v).prod (m.h v))
    (fun v => (l.ready.join v).prod (m.ready.join v))
  ⟨e.choose, e.choose_spec.choose,
    l.A.prod m.A, l.c.prod m.c, (fun v => (l.h v).prod (m.h v)),
    e.choose_spec.choose_spec⟩

end

private def bar (v) (t) : (P.hot v).Link (fun i => (l.A i).bar v t) (F.bar v t) :=
  (l.h v).window (l.ready.join v) ((l.ready.join v).down t)

private theorem trace (v t X) :
    (l.bar v t).cut (fun i => (l.A i).trace v t (X i)) = F.trace v t (l.c.cut X) := by
  unfold Contour.trace
  rw [← l.ready.track]
  exact (l.h v).window_cut_sub ..

private theorem defect {v a b g}
    (maps : (l.h v).Maps (m.h v) b g) (hg : g.Sends (F.base v) (G.base v))
    (spec : ∀ i, (l.A i).Spec (m.A i) (a i) v (b i)) (X Y t) :
    s.Reads (fun i => (spec i).defect (X i) (Y i) t)
      (F.defect G (l.c.map m.c a) hg (l.c.cut X) (m.c.cut Y) t) := by
  have bar : (l.bar v t).map (m.bar v t) (fun i => (spec i).bar t) =
      F.barMap G hg t :=
    maps.win (l.ready.join v) ((l.ready.join v).down t)
      (m.ready.join v) ((m.ready.join v).down t)
      (fun i => (spec i).sends) (fun i => (spec i).sends.down t)
  unfold Bundle.Spec.defect Contour.defect
  apply ScoreScale.Reads.sub
  · rw [← l.c.cut_map m.c, ← m.c.cut_sup, ← m.trace]
    exact (m.bar v t).reads_len _
  · rw [← bar, ← l.trace, ← m.trace, ← (l.bar v t).cut_map (m.bar v t),
      ← (m.bar v t).cut_sup]
    exact (m.bar v t).reads_len _

variable {l m} {f : F.obj ⟶ₒ G.obj} {g : ∀ v, F.loc v ⟶ₜ G.loc v}

private theorem sends (h : l.Arrow m f g) (v) : (g v).Sends (F.base v) (G.base v) := by
  obtain ⟨a,b,_,maps,_,spec⟩ := h
  exact (maps v).sends (l.ready.join v) (m.ready.join v)
    (.of_forall fun i => (spec i v).sends)

variable [∀ i, (W i).Sound]

private theorem carries [∀ v, (H v).Full]
    (h : l.Arrow m f g) (v) {X Y} (hle : f.map X ≤ Y) :
    (g v).Carries (F.red v X) (G.red v Y) := by
  obtain ⟨a,b,rfl,maps,_,spec⟩ := h
  obtain ⟨X,rfl⟩ := l.c.cut_surj X
  have he : (g v).Carries (F.red v (l.c.cut X))
      (G.red v ((l.c.map m.c a).map (l.c.cut X))) := by
    rw [← l.c.cut_map m.c, ← l.ready.track, ← m.ready.track]
    exact (maps v).carries (.of_forall fun i => (spec i v).sync.carries le_rfl)
  exact fun _ hx => G.red_mono v hle (he hx)

variable [C.Full]

omit [∀ i, (W i).Sound] in
theorem relax (l : P.Ticket F) (hs : s.Free) :
    Relax (l.A.Cap l.c) l.d (Relax.bias (l.A.Cap l.c)) :=
  Relax.relax_deg (BundleFam.closed_cap l.c hs) (BundleFam.cap_bdd l.c l.ready.fits)

private theorem rebate (hs : s.Free)
    (h : l.Arrow m f g) (X Y) (t : Finset V) (w : V → ℝ) :
    l.d X + m.d Y + ↑(∑ v ∈ t, wt v * F.defect G f (sends h v) X Y (w v)) ≤
      l.d (X ⊓ f.comap Y) + m.d (f.map X ⊔ Y) := by
  obtain ⟨a,b,rfl,maps,int,spec⟩ := h
  refine le_trans (BundleFam.relax_grade l.c m.c l.ready.fits m.ready.fits
    (l.relax hs) (m.relax hs) a _ rfl (b := 0) X Y ?_) (by simp)
  rintro X Y rfl rfl
  refine ⟨fun i => ∑ v ∈ t, wt v * (spec i v).defect (X i) (Y i) (w v), _, ?_, s.reads_zero, ?_⟩
  · exact ScoreScale.Reads.sum fun v _ =>
      (defect l m (maps v) _ (fun i => spec i v) X Y _).const_mul _
  · refine .of_forall fun i => ?_
    exact Bundle.Fee.rebate (int i) _ _ _ _ fun v _ => ⟨_,_,spec i v,le_rfl⟩

end Ticket

variable [∀ i, (W i).Sound] [C.Full] [C.Bounded]
variable [∀ v, (H v).Full] [∀ v, (H v).Bounded]

variable (P)

@[implicit_reducible]
def kit (pos : ∀ v, 0 < wt v) : Kit wt where
  pos := pos
  C := C
  H := H
  motion := M
  unit := P.unit
  cFull := inferInstance
  cBounded := inferInstance
  hFull := inferInstance
  hBounded := inferInstance
  Label := P.Ticket
  d := Ticket.d
  prod l m := Ticket.prod l m
  Arrow := Ticket.Arrow

theorem kit_law (pos) (hs : s.Free) (has : ∃ A : BundleFam W, s.FitsBundle A) :
    (P.kit pos).Law where
  has :=
    let ⟨A,ha⟩ := has
    let ⟨_,_,_,e⟩ := P.has ha
    ⟨_, ⟨Ticket.mk A _ _ e⟩⟩
  rank_red l := l.ready.rank_red
  red_bot l := l.ready.red_bot
  red_top l := l.ready.red_top
  d_bot l := Relax.deg_bot (BundleFam.cap_bot l.c)
  good_top l :=
    let ⟨_,h⟩ := BundleFam.cap_top l.c l.ready.fits
    ((WithBot.bot_lt_coe _).trans_le ((l.relax hs).lower h)).ne'
  bdd l :=
    let ⟨_,h⟩ := BundleFam.cap_bdd l.c l.ready.fits
    ⟨_, fun X => (l.relax hs).bound (h X)⟩
  usc l := (l.relax hs).usc (BundleFam.closed_cap l.c hs)
    (BundleFam.cap_bdd l.c l.ready.fits)
  sends := Ticket.sends
  carries := Ticket.carries
  rebate := Ticket.rebate hs
  id l := ⟨_,_,l.c.map_id, fun v => (l.h v).maps_id,
    fun _ => Bundle.integral_id _, fun _ => Bundle.spec_id _⟩
  zero l m := ⟨_,_,l.c.map_zero m.c, fun v => (l.h v).maps_zero (m.h v),
    fun _ => Bundle.integral_zero .., fun _ => Bundle.spec_zero _ _⟩
  fst l m := ⟨_,_,l.c.map_fst m.c, fun v => (l.h v).maps_fst (m.h v),
    fun _ => Bundle.integral_fst .., fun _ => Bundle.spec_fst _ _⟩
  snd l m := ⟨_,_,l.c.map_snd m.c, fun v => (l.h v).maps_snd (m.h v),
    fun _ => Bundle.integral_snd .., fun _ => Bundle.spec_snd _ _⟩
  inl l m := ⟨_,_,l.c.map_inl m.c, fun v => (l.h v).maps_inl (m.h v),
    fun _ => Bundle.integral_inl .., fun _ => Bundle.spec_inl _ _⟩
  inr l m := ⟨_,_,l.c.map_inr m.c, fun v => (l.h v).maps_inr (m.h v),
    fun _ => Bundle.integral_inr .., fun _ => Bundle.spec_inr _ _⟩
  comp {F G H l m n _ _ _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_comp m.c n.c _ _, fun v => (maps v).comp (maps' v),
      fun i => (int i).comp (int' i), fun i v => (spec i v).comp (spec' i v)⟩
  add {F G l m _ _ _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩ ⟨_,_,rfl,maps',int',spec'⟩
    exact ⟨_,_,l.c.map_add m.c _ _, fun v => (maps v).add (maps' v),
      fun i => (int i).add (int' i), fun i v => (spec i v).add (spec' i v)⟩
  neg {F G l m _ _} := by
    rintro ⟨_,_,rfl,maps,int,spec⟩
    exact ⟨_,_,l.c.map_neg m.c _, fun v => (maps v).neg,
      fun i => (int i).neg, fun i v => (spec i v).neg⟩

end PortalFrame

end OAI.NumberTheory.ShaFiniteness
