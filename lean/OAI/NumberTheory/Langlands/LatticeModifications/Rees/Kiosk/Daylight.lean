module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow

/-!
Positive margins
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk

@[simp] lemma wx_width (s : w.Seed) (a : x.edict.Packet) :
    (w.wx x s a).tag.width = s.grain.width + a.val.tag.width :=
  congrArg (· + _) (zero_add _)

@[simp] lemma wx_yaw (s : w.Seed) (a : x.edict.Packet) :
    (w.wx x s a).tag.yaw = a.val.tag.yaw :=
  (congrArg (· + _) (zero_add _)).trans (zero_add _)

@[simp] lemma wy_width (w : Kiosk B) (b : y.edict.Packet) :
    (w.wy y b).tag.width = w.satellite.width + b.val.tag.width :=
  congrArg (· + _) (zero_add _)

@[simp] lemma wy_yaw (w : Kiosk B) (b : y.edict.Packet) :
    (w.wy y b).tag.yaw = b.val.tag.yaw :=
  (congrArg (· + _) (zero_add _)).trans (zero_add _)

namespace Ready

variable (u : w.Ready p)

include u

lemma grown (s : w.Seed) : w.hedge.Grown s.grain := u.pred _ s.grown

lemma width_le {s t : w.Seed} (k : s.Forward t) : s.grain.width ≤ t.grain.width :=
  le_of_tendsto_of_tendsto (u.grown s).width.tendsto (u.grown t).width.tendsto k

lemma supports (s : w.Seed) : x.F.supports s.grain.width := by
  have e := (u.grown s).width.supports
  rw [congrArg Station.F u.yard] at e
  exact e

lemma supports_y : y.F.supports w.satellite.width :=
  u.satellite.approaches.supports

variable (h : x.edict.Basic)
include h
lemma cx_forward {c} {s t} {a} (k : s.Forward t) (z : w.cx x c s a) :
    w.cx x c t a := by
  simp only [cx, Margin, wx_width, wx_yaw] at z ⊢
  by_cases e : t.grain.width = s.grain.width
  · rwa [e]
  have j : x.edict.head.live (t.grain.width - s.grain.width) 0 :=
    u.fits.saddle.left.source.live_hor (fun i hi => by simp [u.supports _ i hi])
      (sub_nonneg.mpr (u.width_le k)) (sub_ne_zero.mpr e)
  have l := h.heading.live_add j z
  rwa [zero_add, ← add_sub_assoc, ← add_assoc, sub_add_cancel] at l

lemma wide_cx (c) : Wide (w.cx x c) :=
  fun _ _ _ h' _ => u.cx_forward h (Yard.forward h')

end Ready

private lemma active_high (h : x.edict.Basic) {z} (e : x.F.supports z) (c : ℚ) :
    x.test.Tail (fun a =>
      x.edict.head.live (z + a.val.tag.width - c • x.F.extend x.H) a.val.tag.yaw) := by
  let q := z - c • x.F.extend x.H
  have d : x.F.supports q := fun i hi => by
    simp [q, e i hi, x.F.supports_extend x.H i hi]
  refine ⟨-Lab.qr (x.edict.head.label q 0), fun a ha => ?_⟩
  dsimp only
  rw [add_comm, add_sub_assoc]
  apply h.heading.live_of_pos
  · intro i hi
    change _ + q i = 0
    rw [d i hi, add_zero]
    exact (Edict.parcel a).approaches.supports i hi
  · unfold PIT.Heading.pos
    rw [← add_zero a.val.tag.yaw]
    rw [h.heading.label_add, map_add]
    rw [sub_neg_eq_add] at ha
    exact ha

private lemma static_high {d : Deck x} (g : d.Good)
    (hp : ∀ i, 0 < x.H i) (health : x.P.Healthy) (hn : x.F.Nonempty)
    {z} (e : x.F.supports z) (c : ℚ) :
    ∃ l, ∀ a : d.Line, l ≤ a.level →
      x.edict.head.live (z + (d.f.obj a).val.tag.width - c • x.F.extend x.H)
        (d.f.obj a).val.tag.yaw := by
  obtain ⟨b, hb⟩ := Finite.exists_le (fun i : x.F => (c * x.H i - z i) / x.H i)
  obtain ⟨l, hl⟩ := g.wide (b+1)
  refine ⟨l, fun a h => ?_⟩
  rw [g.yaw]
  let q := z + (d.f.obj a).val.tag.width - c • x.F.extend x.H
  have u : x.F.supports q := fun i hi => by
    simp [q, e i hi, Face.extend_apply, hi,
      (Edict.parcel (d.f.obj a)).approaches.supports i hi]
  have n (i) (hi : i ∈ x.F) : 0 < q i := by
    have r := hl a h i
    simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Face.extend_apply, dite_eq_left hi] at r ⊢
    have k := (div_le_iff₀ (hp _)).mp (hb ⟨i,hi⟩)
    dsimp only [Subtype.coe_mk] at k
    linarith [hp ⟨i,hi⟩]
  apply health.live_hor u
  · intro i
    by_cases a : i ∈ x.F
    · exact (n i a).le
    · exact (u i a).ge
  · obtain ⟨i,hi⟩ := hn
    exact fun E => (n i hi).ne' (congrFun E i)


def ProbeHighLaw : Prop :=
  ∀ (σ : Type), Finite σ → ∀ d : σ → ℕ,
    (Probe.spec ℚ d).curtain.High (comap Probe.Line.level atTop)

theorem Ready.positive_high (u : w.Ready p)
    (hx : x.edict.Basic) (hy : y.edict.Basic) (c : ℚ) (i) (s : w.Seed) :
    (active x y i).test.Tail (w.positive x y c i s) := by
  cases i
  · change x.test.Tail (w.cx x c s)
    refine Test.Tail.mono (active_high hx (u.supports s) c) ?_
    intro a h
    rwa [cx, Margin, wx_width, wx_yaw]
  · change y.test.Tail (w.cy y c s)
    refine Test.Tail.mono (active_high hy u.supports_y c) ?_
    intro a h
    rwa [cy, Margin, wy_width, wy_yaw]

theorem Ready.other_high (u : w.Ready p)
    (c : ℚ) (i) {d : Deck (passive x y i)} (g : d.Good) (s : w.Seed) :
    ∀ᶠ a in comap Probe.Line.level atTop, w.other x y c i s (d.f.obj a) := by
  cases i
  · obtain ⟨n,h⟩ := static_high (x := y) g u.fits.saddle.pos_y u.fits.saddle.right.source
      u.nonempty_right u.supports_y c
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop n)] with a ha
    change w.cy y _ s _
    erw [cy, Margin, wy_width, wy_yaw]
    exact h _ ha
  · obtain ⟨n,h⟩ := static_high (x := x) g u.fits.saddle.pos_x u.fits.saddle.left.source
      u.nonempty_left (u.supports s) c
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop n)] with a ha
    change w.cx x _ s _
    erw [cx, Margin, wx_width, wx_yaw]
    exact h _ ha

theorem Ready.valid (t : ProbeHighLaw) [RoofLaw]
    {a P R} (u : w.Ready p) (g : w.Credit (x := x) (y := y) (v := v) a P R)
    (c : ℚ) (i) {d : Deck (passive x y i)} (h : d.Good) :
    (w.rack x y c i d).Valid := by
  have a : (active x y i).test.Good := by cases i; exact g.good_left; exact g.good_right
  exact ⟨⟨by
        cases i
        · intros s k f _ _; exact id
        · exact fun _ _ f hf _ => u.wide_cx g.basic_left c f hf _
      , _, t _ h.finite _, u.other_high c i h⟩,
      ⟨by
        cases i
        · exact u.wide_cx g.basic_left c
        · intros s k f _ _; exact id
      , (active x y i).test.high,
        fun q h => (a.resolves q h).curtain,
        u.positive_high g.basic_left g.basic_right c i⟩⟩

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
