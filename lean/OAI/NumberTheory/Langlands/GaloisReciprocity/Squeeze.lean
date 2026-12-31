module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Scroll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Radial squeeze: age bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}

/-- Ingredient supplied by the depth estimate in emitter variance. -/
class AgeReach (P : PrimePlaces R) : Prop where
  include_range {L : ℝ} {T : ETape P L} (H : T.Valid)
    (p : Nat.Primes) (B : Box L) {u w : ℝ} (le : u ≤ w) {s} (step : w-u = s * logPrime p)
    {a b : ℝ} (win : a ≤ b) {δ} (dep : b-a ≤ δ * logPrime p * B.band.lower)
    {C} (sub : C ≤ B) (band : C.band = B.band) (ag : C.age ≤ B.age-s-2*δ) :
    (T.resR p B C u a b).range ≤ (T.radSR p p B u w a b).range

variable {t : Terrain} {I J : AgeCanvas t L} {p : Nat.Primes} {x y z d : ℝ}

namespace AgeCanvas

/-- Error coefficient for an inclusion from band J to I. -/
def toll (I J : AgeCanvas t L) (p : Nat.Primes) : ℝ :=
  (2 * I.margin p + J.margin p) * I.band.len

lemma toll_pos (I J : AgeCanvas t L) (p) : 0 < I.toll J p :=
  mul_pos (add_pos (mul_pos (by norm_num) (I.margin_pos _)) (J.margin_pos _)) I.band.len_pos

/-- Step needed to annihilate the slot on J of age y, at duration d. -/
def jump (J : AgeCanvas t L) (p : Nat.Primes) (y d : ℝ) : ℝ :=
  (y + d * J.margin p) * logPrime p

lemma jump_nonneg (J : AgeCanvas t L) (p) (hy : 0 < y) (hd : 0 ≤ d) : 0 ≤ J.jump p y d :=
  mul_nonneg (add_nonneg hy.le (mul_nonneg hd (J.margin_pos _).le)) (logPrime_pos _).le

end AgeCanvas

namespace Fit

variable (H : Fit T)
include H

lemma slot_weight (p B w) (hd : 0 ≤ d) :
    wt (⊤ : Sb (slot T p B w 0 d)) = d * (T.mult * B.mass) := by
  rw [wt_deg,R.deg_top]
  have e := (P.place p).deg_reduce 0 d (T.S B w).obj
  rw [H.places.weight trivial, show Arith.width 0 d = d by simp [Arith.width,hd], one_mul,
    ← (T.S B w).rank_eq_rk] at e
  exact e.trans (congrArg (d * ·) (H.rankS B w))

lemma jump_zero (J : AgeCanvas t L) (p) (hy : 0 < y) (hd : 0 ≤ d) (w) :
    T.radSR p p (J.frame y) w (w + J.jump p y d) 0 d = 0 := by
  rcases H.cases with h|h
  · apply h.lower p (J.frame y) (le_add_of_nonneg_right (J.jump_nonneg p hy hd)) hd
    rw [Box.lowerDepth,add_sub_cancel_left, J.age hy, J.frame_band,
      AgeCanvas.jump, add_mul,add_sub_cancel_left,sub_zero]
    exact ((J.margin_le p).mp le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) J.band.lower_pos.le)
  · exact (h.slotR ..).onlyFrom

lemma wt_range (I : AgeCanvas t L) (hx : 0 < x) (xz : x ≤ z) (hd : 0 ≤ d) (p w) :
    wt (T.resR p (I.frame z) (I.frame x) w 0 d).range =
      x * (d * I.band.len * T.mult) := by
  rw [← Mor.push_top, wt_monic (H.resR_monic p (I.mono hx xz) w 0 d),
    H.slot_weight _ _ _ hd, I.mass hx]
  ring

lemma range_mono (p) {A B C : Box L} (h : B ≤ A) (k : C ≤ B) (w a b) :
    (T.resR p A C w a b).range ≤ (T.resR p A B w a b).range := by
  rcases H.cases with m|m
  · rw [←m.res_resR p w h k, Mor.range_seq]
    exact Mor.push_le_range ..
  · exact (m.slotR ..).onlyCut.le

lemma jump_loss [AgeReach P] (I J : AgeCanvas t L)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y = z) (hd : 0 ≤ d)
    (p : Nat.Primes) (w) :
    bite (T.resR p (I.frame z) (I.frame x) w 0 d).range
      (T.radSR p p (I.frame z) w (w + J.jump p y d) 0 d).range ≤
      T.mult * I.toll J p * d^2 := by
  let z' := x - d * (2 * I.margin p + J.margin p)
  have z'x : z' ≤ x :=
    sub_le_self _ (mul_nonneg hd (by have := I.margin_pos p; have := J.margin_pos p; positivity))
  have xz : x ≤ z := by linarith
  rw [bite, H.wt_range I hx xz hd, sub_le_comm,
    show x * (d * I.band.len * T.mult) - T.mult * I.toll J p * d^2 =
        z' * (d * I.band.len * T.mult) from by dsimp [AgeCanvas.toll,z']; ring]
  have tidy : Tidy (slot T p (I.frame z) w 0 d) := tidy_deg _
  by_cases hz' : 0 < z'
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hz')
      (mul_nonneg (mul_nonneg hd I.band.len_pos.le) H.mult_nonneg)).trans (tidy.wt_nonneg _)
  rw [← H.wt_range I hz' (z'x.trans xz) hd p w]
  apply tidy.mono
  apply le_inf (H.range_mono p (I.mono hx xz) (I.mono hz' z'x) w 0 d)
  rcases H.cases with m|m
  · exact AgeReach.include_range m p (I.frame z)
      (le_add_of_nonneg_right (J.jump_nonneg p hy hd))
      (s := y + d * J.margin p) (add_sub_cancel_left ..)
      hd (δ := d * I.margin p) (by rw [sub_zero]; exact (I.margin_le p).mp le_rfl)
      (I.mono hz' (z'x.trans xz)) rfl
      (by rw [I.age hz', I.age (hx.trans_le xz)]; dsimp only [z']; linarith)
  · exact (m.slotR ..).onlyCut.le

end Fit

namespace Squeeze

section
variable {D C : Ac.{0}} [Abel C] [Calibrate C]

/-- Two competing maps `r s : W → B`. On a selected subobject of W, r is
zero, s has image the selected subobject of B. Globally, s is even an iso. -/
lemma bite_relative {W B : C} (hw : Tidy W)
    (r s : Mor W B) (hs : s.IsIso) {y z : Sb B} {z' : Sb W}
    (hy : s.pull y ≤ r.pull y) (hr : z' ≤ r.ker) (hz : s.push z' = z) (x : Sb W) :
    bite (r.push x) y ≤ bite (s.push x) (y ⊔ z) := by
  rw [bite_gc,bite_gc]
  apply hw.bite_anti
  rw [hs.epic.pull_sup, ←hz, hs.monic.pull_push]
  exact sup_le hy (hr.trans (r.ker_le_pull _))

variable {U W B : AF D C} {m n : D}

omit [Calibrate C] in
lemma push_map_range (f : AT U B) (M : Mor m n) :
    (f.app n).push (U.map M).range = (B.map M).push (f.app m).range := by
  rw [←Mor.push_top, ←Mor.seq_push, f.natural, Mor.seq_push, Mor.push_top]

lemma bite_matrix (M : Mor m n) (f : AT U B) (r s : AT W B)
    (hw : Tidy (W n)) (hb : ∀ k, Tidy (B k))
    (iso : ∀ k, (s.app k).IsIso)
    {y z : Sb (B n)} {z' : Sb (W n)}
    (hy : (s.app n).pull y ≤ (r.app n).pull y)
    (hr : z' ≤ (r.app n).ker) (hz : (s.app n).push z' = z)
    {ε} (loss : bite (f.app m).range (r.app m).range ≤ ε) :
    bite ((f.app n).push (U.map M).range) y ≤
      ε + bite (B.map M).range (y ⊔ z) := by
  apply le_trans ((hb _).bite_triangle _ ((r.app n).push (W.map M).range) _)
  apply add_le_add
  · rw [push_map_range, push_map_range]
    exact ((hb m).bite_push _ _ _).trans loss
  · apply le_trans (bite_relative hw _ _ (iso n) hy hr hz _)
    rw [push_map_range, (iso m).epic.range, Mor.push_top]

end

open Packet

abbrev red (T : ETape P L) (p d A w) :=
  (P.place p).redArrays 0 d (T.S A w)

def rad (T : ETape P L) (p d A w v) (q : Nat.Primes) : AT (red T p d A v) (red T p d A w) :=
  lArrow (P.place p) 0 d _ _ (T.radS q A w v)

variable (T) (H : Fits T) {m n : Mat}

include H in
lemma squeeze [AgeReach P] (I J : AgeCanvas t L)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y = z) (hd : 0 ≤ d)
    (p : Nat.Primes) (M : Mor m n)
    (Y : ∀ w, Sb (red T p d (I.frame z) w n))
    (f : ∀ w, Mor (Fit.slot (T.array n) p (J.frame y) w 0 d)
      (Fit.slot (T.array n) p (I.frame z) w 0 d))
    (send : ∀ {w v} (_ : w ≤ v),
      ((T.array n).radSR p p (I.frame z) w v 0 d).push (Y v) ≤ Y w)
    (away : ∀ {q} (_ : q ≠ p) {w v} (_ : w ≤ v),
      ((T.array n).radSR p q (I.frame z) w v 0 d).push (Y v) = Y w)
    (comm : ∀ q {w v}, w ≤ v →
      f v ≫ₐ (T.array n).radSR p q (I.frame z) w v 0 d =
      (T.array n).radSR p q (J.frame y) w v 0 d ≫ₐ f w)
    (w : ℝ) :
    bite (((T.array n).resR p (I.frame z) (I.frame x) w 0 d).push
        ((red T p d (I.frame x) w).map M).range) (Y w) ≤
      (T.array m).mult * I.toll J p * d^2 +
      bite ((red T p d (I.frame z) w).map M).range (Y w ⊔ (f w).range) := by
  let v := w + J.jump p y d
  let q := Fit.spare p
  have ne : q ≠ p := Fit.spare_ne p
  have wv : w ≤ v := le_add_of_nonneg_right (J.jump_nonneg p hy hd)
  let R (s) := rad T p d (I.frame z) w v s
  let L : AT (red T p d (I.frame x) w) (red T p d (I.frame z) w) :=
    lArrow (P.place p) 0 d _ _ (T.res (I.frame z) (I.frame x) w)
  have iso k : ((R q).app k).IsIso := (H k).radR_iso ne (I.frame z) wv 0 d
  have tidy B u k : Tidy (red T p d B u k) :=
    tidy_deg (P.reduce p 0 d (((T.array k).S B u).obj))
  refine bite_matrix M L (R p) (R q) (tidy ..) (tidy _ _) iso
    (z' := (f v).range) ?_ ?_ ?_ ((H m).jump_loss I J hx hy sum hd p w)
  · have e : ((R q).app n).push (Y v) = Y w := away ne wv
    rw [show ((R q).app n).pull (Y w) = Y v by rw [← e, (iso n).monic.pull_push]]
    exact Mor.push_le_iff.mp (send wv)
  · change _ ≤ ((T.array n).radSR p p _ w v 0 d).ker
    rw [← Mor.pull_bot, ← Mor.push_le_iff, ←Mor.range_seq, comm p wv,
      (H n).jump_zero J p hy hd w, Mor.zero_seq, Mor.range_zero]
  · change ((T.array n).radSR p q _ w v 0 d).push _ = _
    rw [←Mor.range_seq, comm q wv, Mor.range_seq, ((H n).radR_iso ne _ wv 0 d).epic.range,
      Mor.push_top]

end Squeeze

namespace Paint

variable {σ : Roster} {g : Paint σ t T} (h : g.Active)

include h in
lemma Active.sheet_send (p : t.good) (q : Nat.Primes) (i) (A : t.Frame L) {w v}
    (hd : 0 ≤ d) (wv : w ≤ v) :
    (g.sheet p i A v 0 d).Sends (g.sheet p i A w 0 d) (Squeeze.rad T p d A w v q) := by
  intro k r
  exact (h.for_ink p r.2).sends.rad_le (h.fit k) (h.pure _).stable q (r.1-i) A hd wv

include h in
lemma Active.sheet_away (p : t.good) {q : Nat.Primes} (ne : q ≠ p.val) (i) (A : t.Frame L) {w v}
    (hd : 0 ≤ d) (wv : w ≤ v) {k} (e : PPTerm σ.Local k) :
    ((Squeeze.rad T p d A w v q).app k).push ((g.sheet p i A v 0 d).term e) =
      (g.sheet p i A w 0 d).term e := by
  refine Page.term_push (g.sheet p i A v 0 d) (g.sheet p i A w 0 d)
    (Squeeze.rad T p d A w v q) (fun k => (h.fit k).radR_iso ne _ wv 0 d) ?_ e
  intro k r
  exact (h.for_ink p r.2).away (r.1-i) ne trivial trivial wv hd

variable {h}

lemma Stair.Sound.lower [AgeReach P] {p : t.good} {i j : ℤ}
    {s : g.Stair p i j (I.frame z) (J.frame y)}
    (hs : s.Sound h 0 d)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y = z) (hd : 0 ≤ d)
    (q : Chime σ.Local) (w) :
    g.beat q p i (I.frame x) w d ≤
      (T.array q.src).mult * I.toll J p * d^2 + s.rise q w d := by
  have bound := Squeeze.squeeze T h.fit I J hx hy sum hd p q.mat
    (fun v => (g.sheet p i (I.frame z) v 0 d).term q.y)
    (fun v => (s.step v 0 d).app q.dst)
    (fun le => (h.sheet_send p p i _ hd le).term q.y)
    (fun {_} ne {_ _} le => h.sheet_away p ne i _ hd le q.y)
    (fun r {_ _} le => hs.rad r le q.dst)
    w
  have r := h.sheet_enters (I.mono hx (show x ≤ z by linarith)) p i w hd
  rw [beat, Chime.delta, ← r.chord q.chord, ← bite_gc, q.range,
      Stair.rise, Chime.rel, q.range]
  exact bound

end Paint

end OAI.NumberTheory.Langlands.GaloisReciprocity
