module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Checkpoint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Page
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spell
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# Paints and broad widths

## Broad continuation of cheap and horizontally backed glyphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

namespace Fit

variable (H : Fit T)
include H

theorem mult_nonneg : 0 ≤ T.mult := by
  rcases H.cases with s|e
  · exact s.mult_pos.le
  · exact le_of_eq e.mult.symm

theorem rankS (X w) : (T.S X w).rank = T.mult * X.mass := by
  rcases H.cases with s|e
  · exact s.rankS X w
  · rw [e.mult, zero_mul]
    exact (len R.G).isZero (e.slotG X w)

theorem rankT {w} (hw : 0 ≤ w) : (T.T w).rank = T.mult * w := by
  rcases H.cases with s|e
  · exact s.rank hw
  · rw [e.mult, zero_mul]
    exact (len R.G).isZero (e.tapeG w)

theorem rankS_top (X w) :
    rk (⊤ : (T.S X w).Cut) = T.mult * X.mass := by
  rw [← H.rankS X w]
  exact (len R.G).sb_top _

theorem rankT_top {w} (hw : 0 ≤ w) :
    rk (⊤ : (T.T w).Cut) = T.mult * w := by
  rw [← H.rankT hw]
  exact (len R.G).sb_top _

theorem ev_radT (p X) {u w} (h : 0 ≤ u) (e : u ≤ w) :
    T.evG X w ≫ₐ T.radTG p u w = T.radSG p X u w ≫ₐ T.evG X u := by
  rcases H.cases with s|z
  · exact s.ev_radTG p X h e
  · exact (z.slotG X w).onlyFrom

theorem len_lt (X : Box L) : X.band.len < 1 :=
  (X.band.len_le.trans H.short).trans_lt (by norm_num)

theorem mass_lt (X : Box L) : X.mass < X.age := by
  rw [Box.mass]
  simpa using mul_lt_mul_of_pos_left (H.len_lt X) X.pos

theorem zone {t : Terrain} (X : t.Frame L) (z : Zone) :
    z.allows X (z.atWidth X) := by
  cases z with
  | full => trivial
  | broad => exact H.mass_lt X.val

theorem cut_upper {X w} (y : (T.S X w).Cut) :
    rk y ≤ T.mult * X.age :=
  calc
    _ ≤ rk (⊤ : (T.S X w).Cut) := rk_mono le_top
    _ = _ := H.rankS_top X w
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.mass_lt X).le H.mult_nonneg

end Fit

namespace Glyph

variable (H : Fit T) {t : Terrain} {z : Zone} {x : Glyph t T}

theorem Backing.expand {ρ h} (b : x.Backing z ρ h) (s : x.Stable z) :
    (x.expand H).Backing .full ρ h where
  clear := b.clear
  length := b.length
  slot := by
    intro X w _
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    rw [H.flow_rk ((s.expand H).flow H q X) w (ceilingWidth X),
      s.expand_eq H (z.ceiling X), b.slot (z.ceiling X)]
  rad := b.rad
  ev := by
    intro X w _ hw
    obtain ⟨v,a,e⟩ := z.high X w
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    rw [← s.expand H q trivial trivial e, s.expand_eq H a, ← Mor.seq_push,
      ← H.ev_radT q X hw e, Mor.seq_push]
    exact le_trans (Mor.push_mono _ (b.ev a (hw.trans e))) (b.rad q hw e)

theorem Backed.expand (b : x.Backed z) (s : x.Stable z) :
    (x.expand H).Backed .full := by
  obtain ⟨_, _, b⟩ := b
  exact ⟨_, _, b.expand H s⟩

theorem expand_full (s : x.Stable .full) : x.expand H = x :=
  funext fun _ => funext fun _ => s.expand_eq H trivial

variable {r ε c : ℝ}

private theorem budget_expand (X : Box L) (hr : 0 < r) {m} (hm : m ≤ T.mult * X.age) :
    budget X r c ≤ allowance .full X r (c + 10 * T.mult / r) m := by
  rw [allowance, le_sub_iff_add_le]
  have pos := X.pos
  have pos' := X.band.lower_pos
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (by unfold shift; positivity)))
  unfold budget shift
  rw [add_mul (a := c), div_mul_cancel₀ _ (ne_of_gt hr)]
  apply le_of_eq
  ring

theorem Pays.expand_broad (hx : x.Pays .broad r ε c) (s : x.Stable .broad) (hr : 0 < r) :
    (x.expand H).Pays .full r ε (c + 10 * T.mult / r) := by
  intro X l
  obtain ⟨y,e,d⟩ := hx X l
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have m : Zone.full.atWidth X ≤ Zone.broad.atWidth X := X.val.pos.le
  refine ⟨(T.radSG q X _ _).push y, ?_, ?_⟩
  · rw [← s.expand H q trivial trivial m, s.expand_eq H (H.zone X .broad)]
    exact (Mor.dist_push_le ..).trans e
  · have d' := Bundle.Integral.d_le_d_push
      (by exact ⟨_,rfl⟩) (H.radG_iso q X m).monic y
    exact (EReal.neg_le_neg_iff.mpr d').trans (d.trans
      (EReal.coe_le_coe_iff.mpr (budget_expand _ hr (H.cut_upper _))))

theorem Cheap.expand (h : x.Cheap z r) (s : x.Stable z) (hr : 0 < r) :
    (x.expand H).Cheap .full r := by
  cases z with
  | full => rwa [expand_full H s]
  | broad =>
    intro ε he
    obtain ⟨c,g⟩ := h ε he
    exact ⟨_, g.expand_broad H s hr⟩

end Glyph

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Readings of paints
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

open Packet

variable {t : Terrain} {σ : Roster}

namespace Paint

variable (g : Paint σ t T)

/-- Generic slot readout as a page. -/
def face (X : t.Frame L) (w : ℝ) : Page σ.V R.G where
  base := (T.S X w).genArrays
  atVar x := g.glyph x X w

/-- Local slot readout as a page. -/
def view (p : t.good) (X : t.Frame L) (w a b : ℝ) : Page σ.Local R.C where
  base := (P.place p).redArrays a b (T.S X w)
  atVar x := g.ink p x.2 x.1 X w a b

theorem face_term (X w) {k} (x : PPTerm σ.V k) :
    (g.face X w).term x = g.gen X w x := rfl

theorem view_term (p X w a b) {k} (x : PPTerm σ.Local k) :
    (g.view p X w a b).term x = g.joint X w p a b x := rfl

end Paint

/-! Natural transformations on readout pages with components exactly
slot arrows on the array tape. -/

def gArrow (A B : R.Bundle) (f : Mor A.obj B.obj) :
    AT A.genArrays B.genArrays where
  app k := (A.array k).map (B.array k) (A.objArrayHom B f k)
  natural r := by
    rw [Bundle.map_objArrayHom, Bundle.map_objArrayHom]
    exact A.genArrayHom_nat B _ r

def lArrow (v : R.Place) (a b) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    AT (v.redArrays a b A) (v.redArrays a b B) where
  app k := (v.reduce a b).map (A.objArrayHom B f k)
  natural r := by
    exact ((v.reduce a b).map_seq _ _).symm.trans <|
      (congrArg ((v.reduce a b).map) (A.objArrayHom_nat B f r)).trans <|
        (v.reduce a b).map_seq _ _

def wArrow (v : R.Place) (a b) (A B : R.Bundle)
    (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)) :
    AT (v.redArrays a b A) (v.redArrays a b B) where
  app := v.arrayHom a b A B f
  natural := v.arrayHom_nat a b A B f

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Broad continuation and width independence of paints and task results
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

open Packet

theorem Fit.away_len (H : Fit T) {p q} (ne : q ≠ p) {X a b x}
    (h : (H.away ne X a b).Carries x) (u w) :
    (P.place p).len (x u).obj = (P.place p).len (x w).obj := by
  apply mul_left_cancel₀ (P.place p).weight_ne_zero
  rw [Place.weight_mul_len, Place.weight_mul_len]
  suffices e : ∀ {u w}, u ≤ w → R.deg (x u).obj = R.deg (x w).obj from
    (le_total u w).elim (fun l => e l) (fun l => (e l).symm)
  intro u w l
  rw [← h l]
  exact R.deg_push_of_monic ((H.away ne X a b).iso l).monic _

namespace Paint

variable {t : Terrain} {σ : Roster}

def expand (g : Paint σ t T) (H : Fits T) : Paint σ t T where
  glyph x := (g.glyph x).expand (H _)
  ink p _ x := (g.ink p x).expand (H _)

variable (H : Fits T) {g : Paint σ t T} {z : Zone}

theorem Warm.expand (h : g.Warm z) (hp : 0 < T.mult) :
    (g.expand H).Warm .full where
  pure x := (h.pure x).expand (H _)
  cheap x := (h.cheap x).expand (H _) (h.pure x).stable hp
  for_ink p _ x := (h.for_ink p x).expand (H _) (h.pure _).stable
  flat p _ x := by
    have hi := h.for_ink p (σ.hs x)
    refine Ink.check_flat (H _) (hi.expand (H _) (h.pure _).stable).toPure ?_
    intro j X a b ab
    refine ⟨ceilingWidth X, ?_⟩
    simp only [Paint.expand]
    rw [hi.expand_eq (H _) _ (z.ceiling X) ab, hi.expand_eq (H _) _ (z.ceiling X) ab]
    exact h.flat p x j (z.ceiling X) ab
  backed x := (h.backed x).expand (H _) (h.pure _).stable

theorem Warm.expand_split (h : g.Warm z) {p i u v x} (s : g.Split z p i u v x) :
    (g.expand H).Split .full p i u v x := by
  refine Ink.check_splits (H _)
    ((h.for_ink p u).expand (H _) (h.pure _).stable).toPure
    ((h.for_ink p v).expand (H _) (h.pure _).stable).toPure
    ((h.pure x).stable.expand (H _)) ?_
  intro X a b ab
  refine ⟨ceilingWidth X, ?_⟩
  rw [(h.for_ink p u).expand_eq (H _) _ (z.ceiling X) ab,
      (h.for_ink p v).expand_eq (H _) _ (z.ceiling X) ab,
      (h.pure x).stable.expand_eq (H _) (z.ceiling X)]
  exact s (z.ceiling X) ab

theorem Warm.expand_gen (h : g.Warm z) {X w} (e : z.allows X w) {k} (x : PPTerm σ.V k) :
    (g.expand H).gen X w x = g.gen X w x := by
  unfold gen
  congr 1
  funext a y
  exact (h.pure y).stable.expand_eq (H _) e

theorem Warm.expand_joint (h : g.Warm z) {X w} (e : z.allows X w) (p) {a b}
    (ab : a ≤ b) {k} (x : PPTerm σ.Local k) :
    (g.expand H).joint X w p a b x = g.joint X w p a b x := by
  unfold joint
  congr 1
  funext a y
  exact (h.for_ink p y.2).expand_eq (H _) y.1 e ab

include H

theorem Warm.term_flow (h : g.Warm .full) (X : t.Frame L) {k} (x : PPTerm σ.V k)
    (q : Nat.Primes) :
    ((H k).flow q X).Carries (fun w => g.gen X w x) := by
  intro u w e
  exact (g.face X w).term_push (g.face X u)
    (gArrow _ _ (T.radS q X u w))
    (fun a => (H a).radG_iso q X e)
    (fun y => (h.pure y).stable q trivial trivial e) x

theorem Warm.joint_flow (h : g.Warm .full) (X : t.Frame L) (p : t.good)
    {k} (x : PPTerm σ.Local k) {q : Nat.Primes} (ne : q ≠ p.val) {a b} (ab : a ≤ b) :
    ((H k).away ne X a b).Carries (fun w => g.joint X w p a b x) := by
  intro u w e
  exact (g.view p X w a b).term_push (g.view p X u a b)
    (lArrow _ _ _ _ _ (T.radS q X u w))
    (fun c => (H c).radR_iso ne X e a b)
    (fun y => (h.for_ink p y.2).away y.1 ne trivial trivial e ab) x

theorem Warm.gen_rank (h : g.Warm .full) (X : t.Frame L) (u w)
    {k} (x : PPTerm σ.V k) : rk (g.gen X u x) = rk (g.gen X w x) :=
  (H k).flow_rk (h.term_flow H X x ⟨2,Nat.prime_two⟩) u w

theorem Warm.joint_len (h : g.Warm .full) (X : t.Frame L) (u w) (p : t.good)
    {a b} (ab : a ≤ b) {k} (x : PPTerm σ.Local k) :
    (P.place p).len (g.joint X u p a b x).obj =
    (P.place p).len (g.joint X w p a b x).obj := by
  obtain ⟨r,e⟩ := exists_ne p.val
  exact (H k).away_len e (h.joint_flow H X p x e ab) u w

/-- To record any broad warmup suffices to record a full warmup on the same tape. -/
theorem Warm.records (hp : 0 < T.mult) (h : g.Warm z) {D : Desk t} {d : Spell σ D}
    (r : d.Records (g.expand H) .full) : d.Records g z := by
  have f := h.expand H hp
  have al (X : t.Frame L) : z.allows X (z.atWidth X) := (H Mat.one).zone ..
  constructor
  · intro _ s l _ e c bound
    apply r.generic
    intro X k
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bound X k)
    intro i _
    rw [f.gen_rank H X _ (z.atWidth X), h.expand_gen H (al X)]
  · intro p _ s l _ e c bound
    apply r.pitched
    intro X k a b ab
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bound X k _ _ ab)
    intro i _
    rw [f.joint_len H X _ (z.atWidth X) p ab.le, h.expand_joint H (al X) p ab.le]
  · intro _ _ _ _ _ split
    exact r.split _ _ _ _ _ (h.expand_split H split)

end Paint

end OAI.NumberTheory.Langlands.GaloisReciprocity
