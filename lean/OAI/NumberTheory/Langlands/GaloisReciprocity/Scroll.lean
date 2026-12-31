module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PaintWidth
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SplitPair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.TraceSlot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationCanvas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Band splits of generic and joint local PP readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections
open scoped Ac

namespace Page

variable {D C : Ac.{0}} {V : D → Type} [Abel C]

/-- A direct sum on underlying objects, respecting variables. -/
structure Patch (A B H : Page V C) (f : AT B.base A.base) (g : AT H.base A.base) : Prop where
  sep (a) : Sep (f.app a) (g.app a)
  glue {a} (x : V a) :
    splice (f.app _) (g.app _) (B.atVar x) (H.atVar x) = A.atVar x

variable {A B H : Page V C} {f : AT B.base A.base} {g : AT H.base A.base}
variable (p : Patch A B H f g)
include p

lemma Patch.term {a} (e : PPTerm V a) :
    splice (f.app _) (g.app _) (B.term e) (H.term e) = A.term e := by
  induction e with
  | var x => exact p.glue x
  | top => exact (p.sep _).top
  | bot => exact Sep.bot
  | sup x y hx hy =>
    exact (Sep.sup (B.term x) (B.term y) _ _).trans (congrArg₂ _ hx hy)
  | inf x y hx hy =>
    exact ((p.sep _).inf (B.term x) (B.term y) _ _).trans (congrArg₂ _ hx hy)
  | map m x hx =>
    exact (Sep.push (f.natural m).symm (g.natural m).symm (B.term x) _).trans
      (congrArg _ hx)
  | pre m x hx =>
    exact ((p.sep _).pull (p.sep _) (f.natural m).symm (g.natural m).symm (B.term x) _).trans
      (congrArg _ hx)

lemma Patch.pull {a} (e : PPTerm V a) :
    (f.app _).pull (A.term e) = B.term e ∧ (g.app _).pull (A.term e) = H.term e := by
  rw [←p.term]; exact ⟨(p.sep _).l ..,(p.sep _).r ..⟩

lemma Patch.weight [Calibrate C] {a} (e : PPTerm V a) :
    wt (A.term e) = wt (B.term e) + wt (H.term e) := by
  rw [←p.term]
  have h := Calibrate.modular ((f.app _).push (B.term e)) ((g.app _).push (H.term e))
  rw [disjoint_iff.mp ((p.sep _).disjoint_push ..), Calibrate.bot, add_zero,
    wt_monic (p.sep _).left, wt_monic (p.sep _).right] at h
  exact h

end Page

open Packet

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L} {t : Terrain} {σ : Roster}

def Roster.lower (i : ℤ) {a} (x : σ.Local a) : σ.Local a := (x.1 - i, x.2)

namespace Paint

variable (g : Paint σ t T)

structure Active : Prop extends g.Warm .full where
  fit : Fits T
  dense : Arith.IsDense R

/-- Local joint page with rebasing. -/
def sheet (p : t.good) (i : ℤ) (B : t.Frame L) (w a b) :=
  (g.view p B w a b).rename (Roster.lower i)

end Paint

namespace Ink.For

variable {A B C : t.Frame L} {p : t.good} {a b : ℝ}
variable {x : Glyph t T} {i : Ink t T p}
variable (h : i.For .full x) (hx : x.Pure .full) (H : Fit T)
include h hx H

private lemma splice_zero (s : SplitFrame A B C) (w) (ab : a ≤ b) :
    splice (T.resR p A B w a b) (T.resR p A C w a b) (i 0 B w a b) (i 0 C w a b) =
      i 0 A w a b := by
  refine (tidy_deg _).eq (sup_le ?_ ?_) ?_
  · exact Mor.push_le_iff.mpr (h.restrict _ trivial trivial s.cle ab).ge
  · exact Mor.push_le_iff.mpr (h.restrict _ trivial trivial s.dle ab).ge
  let : (P.spec p).Good := H.places.spec trivial
  have calcDeg (Z : t.Frame L) : R.deg (i 0 Z w a b).obj =
      (P.place p).weight * Arith.width a b * rk (x Z w) := by
    rw [h.zero trivial ab]
    exact (P.spec p).deg_sp ..
  rw [wt_deg, wt_deg]
  change _ ≤ R.deg (splice _ _ _ _).obj
  rw [(H.sep_red s w p ab).deg, calcDeg, calcDeg, calcDeg, hx.split s trivial, mul_add]

lemma splice_all (s : SplitFrame A B C) (j w) (ab : a ≤ b) :
    splice (T.resR p A B w a b) (T.resR p A C w a b) (i j B w a b) (i j C w a b) =
      i j A w a b := by
  obtain ⟨A',B',C',s',u,v,z⟩ := s.crosses p j ab
  have e {F F' : t.Frame L} (co : Cross p (-j) F'.val F.val a b) :
      (T.cross p F' F w a b).pull (i 0 F' w a b) = i j F w a b := by
    rw [h.zero trivial ab]
    exact h.cross_zero j co w
  rw [← e u, ← e v, ← e z, ← h.splice_zero hx H s' w ab]
  apply (H.sep_red s w p ab).pull (H.sep_red s' w p ab)
  · exact ((H.link_res p s.cle w a b).seq (H.link_cross u w)).eq
      ((H.link_cross v w).seq (H.link_res p s'.cle w a b))
  · exact ((H.link_res p s.dle w a b).seq (H.link_cross u w)).eq
      ((H.link_cross z w).seq (H.link_res p s'.dle w a b))

end Ink.For

namespace Paint

variable (g : Paint σ t T)

theorem sheet_term (p i B w a b) {k} (e : PPTerm σ.Local k) :
    (g.sheet p i B w a b).term e = g.joint B w p a b (e.rename (Roster.lower i)) :=
  Page.rename_term ..

set_option backward.isDefEq.respectTransparency.types false in
theorem sheet_zero (p B w a b) {k} (e : PPTerm σ.Local k) :
    (g.sheet p 0 B w a b).term e = g.joint B w p a b e := by
  have r : @Roster.lower σ 0 = fun _ x => x := by
    funext _ x
    simp [Roster.lower]
  rw [sheet_term,r,PPTerm.rename_id]

lemma face_clean (A w) : (g.face A w).Clean := fun _ => tidy_rk _

lemma sheet_clean (p i A w a b) : (g.sheet p i A w a b).Clean := by
  intro k
  change Tidy (P.reduce p a b (((T.S A w).array k).obj))
  exact tidy_deg _

def faceRes (A B w) : AT (g.face B w).base (g.face A w).base :=
  gArrow _ _ (T.res A B w)

def sheetRes (p i A B w a b) :
    AT (g.sheet p i B w a b).base (g.sheet p i A w a b).base :=
  lArrow (P.place p) a b _ _ (T.res A B w)

namespace Active

variable {g} (h : g.Active) {A B C : t.Frame L} {a b : ℝ}
include h

lemma face_patch (s : SplitFrame A B C) (w) :
    (g.face A w).Patch (g.face B w) (g.face C w)
    (g.faceRes A B w) (g.faceRes A C w) where
  sep k := (h.fit k).sep_gen s w
  glue x := (h.pure x).splice_eq (h.fit _) s w

lemma sheet_patch (s : SplitFrame A B C) (p i w) (ab : a ≤ b) :
    (g.sheet p i A w a b).Patch (g.sheet p i B w a b) (g.sheet p i C w a b)
    (g.sheetRes p i A B w a b) (g.sheetRes p i A C w a b) where
  sep k := (h.fit k).sep_red s w p ab
  glue x := (h.for_ink p x.2).splice_all (h.pure _) (h.fit _) s (x.1 - i) w ab

lemma face_enters (le : B ≤ A) (w) :
    (g.face B w).Enters (g.face A w) (g.faceRes A B w) where
  monic k := (h.fit k).resG_monic le w
  pull x := (h.pure x).restrict trivial trivial le

lemma sheet_enters (le : B ≤ A) (p i w) (ab : a ≤ b) :
    (g.sheet p i B w a b).Enters (g.sheet p i A w a b) (g.sheetRes p i A B w a b) where
  monic k := (h.fit k).resR_monic p le w a b
  pull x := (h.for_ink p x.2).restrict (x.1 - i) trivial trivial le ab

lemma good (p) : (P.spec p).Good :=
  (h.fit Mat.one).places.spec trivial

lemma halo (p i A w) (ab : a ≤ b) {c d} (ed : d - c = b - a)
    {k} (e : PPTerm σ.Local k) :
    Halo ((g.sheet p i A w a b).term e) ((g.sheet p i A w c d).term e) := by
  induction e with
  | var x =>
    let := h.dense
    let := h.good p
    exact (h.for_ink p x.2).halo (h.fit _) (x.1-i) A w ab ed
  | top => exact Halo.top
  | bot => exact Halo.bot
  | sup _ _ hx hy => exact hx.sup hy
  | inf _ _ hx hy => exact hx.inf hy
  | map _ _ hx => exact hx.push _
  | pre _ _ hx => exact hx.pull _

lemma translate (p i A w) (ab : a ≤ b) {c d} (ed : d - c = b - a)
    {k} (e : PPTerm σ.Local k) :
    wt ((g.sheet p i A w a b).term e) = wt ((g.sheet p i A w c d).term e) :=
  (h.halo p i A w ab ed e).weight ab ed

lemma wt_len (p : Nat.Primes) {X : R.C} (x : Sb X) :
    wt x = (P.place p).len x.obj := by
  rw [wt_deg, Arith.Place.len, (h.fit Mat.one).places.weight trivial, div_one]

end Active

end Paint

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Age edges and superadditivity in duration
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster} {A B : t.Frame L}
variable {p : t.good} {a b c d w : ℝ} {i j : ℤ}

variable (g : Paint σ t T)

def slide (p i A w a b c d) :
    AT (g.sheet p i A w a b).base (g.sheet p i A w c d).base where
  app _ := (P.place p).slide a b c d _
  natural _ := (P.place p).slide_nat ..

lemma slide_short (p i A w) (ab : a ≤ b) (bc : b ≤ c) (k) :
    ShortExactA ((g.slide p i A w a b a c).app k) ((g.slide p i A w a c b c).app k) :=
  (P.place p).slide_short ab bc ((T.S A w).array k).obj

def Active.bar {g : Paint σ t T} (h : g.Active) (p i A w) (ab : a ≤ b) (bc : b ≤ c) :
    Page.Bar (g.sheet p i A w a b) (g.sheet p i A w a c) (g.sheet p i A w b c) where
  f := g.slide ..
  g := g.slide ..
  enters := {
    monic k := (g.slide_short p i A w ab bc k).monic
    pull x := (h.for_ink p x.2).pre (x.1-i) trivial ab bc
  }
  leaves := {
    epic k := (g.slide_short p i A w ab bc k).epic
    push x := (h.for_ink p x.2).suf (x.1-i) trivial ab bc
  }
  short := g.slide_short _ _ _ _ ab bc

/-- Horizontal family, from B (pitch label j) to A (pitch label i). -/
structure Stair (p : t.good) (i j : ℤ) (A B : t.Frame L) where
  step (w a b : ℝ) : AT (g.sheet p j B w a b).base (g.sheet p i A w a b).base

def stairs (p i A B) : g.Stair p i i A B :=
  ⟨g.sheetRes p i A B⟩

def cross (p i j A B) : g.Stair p i j A B :=
  ⟨fun w a b => wArrow (P.place p) a b _ _ (T.cross p A B w a b)⟩

namespace Stair

variable {g} (s : g.Stair p i j A B)

structure Sound (h : g.Active) (a b : ℝ) : Prop where
  enters (w : ℝ) : (g.sheet p j B w a b).Enters (g.sheet p i A w a b) (s.step w a b)
  link (w : ℝ) (k) : (h.fit k).Link ((s.step w a b).app k)
  rad (q) {u w : ℝ} (le : u ≤ w) (k) :
    (s.step w a b).app k ≫ₐ (T.array k).radSR p q A u w a b =
    (T.array k).radSR p q B u w a b ≫ₐ (s.step u a b).app k

def Through (h : g.Active) (d : ℝ) : Prop :=
  ∀ ⦃a b⦄, a ≤ b → b-a ≤ d → s.Sound h a b

end Stair

variable {g} (h : g.Active)

lemma Active.stairs (p i) (le : B ≤ A) (d) :
    (g.stairs p i A B).Through h d := by
  intro a b ab _
  refine ⟨fun w => h.sheet_enters le p i w ab, fun w k => (h.fit k).link_res p le w a b, ?_⟩
  intro q u w uw k
  rcases (h.fit k).cases with m|m
  · exact m.res_radSR p q le uw a b
  · exact (m.slotR p a b B w).onlyFrom

lemma Active.cross (co : Cross p (j-i) A.val B.val a b) :
    (g.cross p i j A B).Through h (b-a) := by
  intro c d cd le
  have e : Cross p (j-i) A.val B.val c d :=
    ⟨co.band,co.age,cd,le.trans co.bound⟩
  have f (w : ℝ) (k) := (h.fit k).link_cross e w
  refine ⟨?_, f, fun q {_ _} uw k => (h.fit k).cross_radS q e uw⟩
  intro w
  refine ⟨fun k => (f w k).monic, ?_⟩
  intro k x
  have hx := (h.for_ink p x.2).cross (B := A) (C := B) (w := w) (x.1-j) trivial trivial e
  rw [show x.1 - j + (j - i) = x.1 - i by omega] at hx
  exact hx

variable (g)

/-- Gap and relative gap at a duration (origin 0; invariant under translation). -/
def beat (q : Chime σ.Local) (p i A w d) := q.delta (g.sheet p i A w 0 d)

variable {g}
def Stair.rise (s : g.Stair p i j A B) (q : Chime σ.Local) (w d) :=
  q.rel (g.sheet p i A w 0 d) ((s.step w 0 d).app _).range

namespace Active

include h

lemma delta_beat (q : Chime σ.Local) (p i A w) (ab : a ≤ b) (ed : b - a = d) :
    q.delta (g.sheet p i A w a b) = g.beat q p i A w d := by
  rw [beat, q.delta_eq, q.delta_eq]
  have e : d-0 = b-a := by linarith
  rw [h.translate p i A w ab e, h.translate p i A w ab e]

lemma beat_add (q : Chime σ.Local) (p i A w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g.beat q p i A w a + g.beat q p i A w b ≤ g.beat q p i A w (a+b) := by
  have ab := le_add_of_nonneg_right (a := a) hb
  rw [← h.delta_beat q p i A w ab (show a + b - a = b by ring)]
  exact (h.bar p i A w ha ab).superadd (g.sheet_clean _ _ _ _ _ _) q

end Active

lemma beat_nonneg (g : Paint σ t T) (q : Chime σ.Local) (p i A w d) :
    0 ≤ g.beat q p i A w d :=
  (g.sheet_clean p i A w 0 d _).bite_nonneg _ _

namespace Stair.Through

variable {h} {s : g.Stair p i j A B} {D : ℝ} (hs : s.Through h D)
include hs

lemma mono (le : d ≤ D) : s.Through h d :=
  fun _ _ ab k => hs ab (k.trans le)

lemma origin (hd : 0 ≤ D) : s.Sound h 0 D :=
  hs hd (by simp)

lemma beat_le (q : Chime σ.Local) (w) (hd : 0 ≤ D) :
    g.beat q p j B w D + s.rise q w D ≤ g.beat q p i A w D :=
  ((hs.origin hd).enters w).delta_le (g.sheet_clean _ _ _ _ _ _) q

lemma rel_rise (q : Chime σ.Local) (w) (ab : a ≤ b) (ed : b - a = D) :
    q.rel (g.sheet p i A w a b) ((s.step w a b).app _).range = s.rise q w D := by
  have m := hs.origin (by linarith)
  have n := hs ab ed.le
  have e : D - 0 = b-a := by linarith
  have hz := (n.link w q.dst).halo_range (m.link w q.dst)
  rw [rise, Page.rel_eq, Page.rel_eq]
  exact congrArg₂ _
    (((h.halo _ _ _ w ab e _).sup hz).weight ab e)
    (((h.halo _ _ _ w ab e _).sup hz).weight ab e)

lemma rise_add (q : Chime σ.Local) (w) (ha : 0 ≤ a) (hb : 0 ≤ b) (le : a+b ≤ D) :
    s.rise q w a + s.rise q w b ≤ s.rise q w (a+b) := by
  have ab : a ≤ a+b := by linarith
  have lo := hs ha (by linarith)
  have hi := hs ab (by linarith)
  have mid := (hs.mono le).origin (ha.trans ab)
  rw [← (hs.mono (show b ≤ D by linarith)).rel_rise q w ab (by ring)]
  exact (h.bar p i A w ha ab).rel_superadd
    (g.sheet_clean _ _ _ _ _ _) (h.bar p j B w ha ab)
    (lo.enters w) (mid.enters w) (hi.enters w)
    (fun k => (lo.link w k).slide (mid.link w k))
    (fun k => (mid.link w k).slide (hi.link w k))
    q

lemma pull
    (sharp : ∀ q, g.beat q p i A w D ≤ g.beat q p j B w D + s.rise q w D)
    (ab : a ≤ b) (ed : b-a = D) {k} (e : PPTerm σ.Local k) :
    ((s.step w a b).app k).pull ((g.sheet p i A w a b).term e) =
      (g.sheet p j B w a b).term e := by
  apply ((hs ab ed.le).enters w).pull_all (g.sheet_clean _ _ _ _ _ _)
  intro q
  rw [hs.rel_rise q w ab ed, h.delta_beat _ _ _ _ _ ab ed,
    h.delta_beat _ _ _ _ _ ab ed]
  exact sharp q

end Stair.Through

end OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
