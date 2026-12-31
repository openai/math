module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Lens.Tail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Propagate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.LinearCombination

/-!
# Asymptotic loss

The local geometric argument at large width. Grow a window in the
suffix direction. The kernel defining loss contains the kernel for
the shorter window, in the prefix. On the suffix, we count contributions
from two independent sources: the high-frequency part of the numerator,
and (to cover what we owe) the low-frequency part of the denominator.

Thus the increment of loss is bounded below, per unit time, by the
rank of the high-frequency part of the numerator minus that of the
denominator. This covers an interval of window durations proportional
to the cutoff frequency, because the entire high-frequency aperture
is killed (see Vivid).

Integrating gives the asymptotic rate needed for the propagation
argument.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K} {C : R.Bundle} {p : Nat.Primes}
variable {X Y : S.Ink C}
variable {v w a b c : ℝ}

namespace Station

private noncomputable def ker (p) (X Y : S.Ink C) (v w a b : ℝ) : S.Acut C w p a b :=
  S.sp C w p a b (X w) ⊓ S.radBack C p v w p a b (S.sp C v p a b (Y v))

variable (s : S.Station p)
include s

private lemma score :
    S.loss C p p X Y v w a b = rk (ker p X Y v w a b) - Arith.width a b * rk (Y w) := by
  rw [loss_eq, s.rk_sp, ker]

private lemma loss_zero : 0 ≤ S.loss C p p X Y v w b b := by
  rw [s.score, Arith.width, sub_self, max_self, zero_mul, sub_zero]
  exact rk_ap_bot.symm.trans_le (rk_mono bot_le)

private lemma contain (h : a ≤ b) :
    S.slide C w p b c a c (ker p X Y v w b c) ≤ ker p X Y v w a c := by
  have slide {t} {U : S.Acut C t p b c} {Z} (hU : U ≤ S.sp C t p b c Z) :
      S.slide C t p b c a c U ≤ S.sp C t p a c Z :=
    ((S.ferry_slide ..).mono hU).trans ((s.slide_sp C t h le_rfl Z).trans_le inf_le_left)
  refine le_inf (slide inf_le_left) (((S.ferry_radWin ..).gc.galois ..).mp ?_)
  rw [← S.slide_radWin]
  exact slide (((S.ferry_radWin ..).gc.galois ..).mpr inf_le_right)

private lemma prefix_size (i : a ≤ b) (j : b ≤ c) :
    rk (ker p X Y v w b c) + rk (S.slide C w p a c a b (ker p X Y v w a c)) ≤
      rk (ker p X Y v w a c) := by
  rw [← (S.fast_slide _ _ _ i ..).rank, ← gap_prefix i j, gap]
  apply (add_le_add_left _ _).trans_eq (add_sub_cancel ..)
  exact rk_mono (le_inf (s.contain i) ((S.ferry_slide ..).mono le_top))

private lemma suffix_le (i : a ≤ b) (j : b ≤ c) {U : S.Ecut C w}
    (h : S.sp C w p a c U ≤ ker p X Y v w a c) :
    S.sp C w p a b U ≤ S.slide C w p a c a b (ker p X Y v w a c) :=
  (s.slice_sp _ _ i j U).symm.trans_le ((S.ferry_slide ..).mono h)

private lemma grow (i : a ≤ b) (j : b ≤ c) {U V : S.Ecut C w}
    (hu : S.sp C w p a c U ≤ ker p X Y v w a c)
    (hv : S.sp C w p a c V ≤ ker p X Y v w a c)
    (hd : S.sp C w p a b U ⊓ S.sp C w p a b V = ⊥) :
    (b-a)*(rk U + rk V - rk (Y w)) ≤ S.loss C p p X Y v w a c - S.loss C p p X Y v w b c := by
  have k := rk_sup_add_rk_inf (S.sp C w p a b U) (S.sp C w p a b V)
  rw [hd, rk_ap_bot, add_zero, s.rk_sp, s.rk_sp,
    Arith.width, max_eq_left (sub_nonneg.mpr i)] at k
  have q := rk_mono (sup_le (s.suffix_le i j hu) (s.suffix_le i j hv))
  rw [k] at q
  rw [s.score, s.score, Arith.width, max_eq_left (sub_nonneg.mpr (i.trans j)),
    Arith.width, max_eq_left (sub_nonneg.mpr j)]
  linear_combination q + s.prefix_size (X := X) (Y := Y) (v := v) (w := w) i j

private lemma grow_mask {F : Profile K.G} {d : ℝ} (vv : S.Vivid p F d w)
    (hle : Y w ≤ X w) (split : S.Split C F w (Y w))
    (hy : S.rad C p v w (Y w) ≤ Y v)
    (i : a ≤ b) (j : b ≤ c)
    {M : Set K.Z} (hm : MeasurableSet M)
    (kill : S.radWin C p v w p a c (S.aper C w p a c (F.restrict hm)) = ⊥) :
    (b-a)*(rk (X w ⊓ S.slot C w (F.restrict hm)) - rk (Y w ⊓ S.slot C w (F.restrict hm))) ≤
      S.loss C p p X Y v w a c - S.loss C p p X Y v w b c := by
  let V := Y w ⊓ S.slot C w (F.restrict hm.compl)
  have sy : S.sp C w p a c V ≤ ker p X Y v w a c :=
    (s.sp_mono _ _ _ _ (show V ≤ Y w from inf_le_left)).trans
      (le_inf (s.sp_mono _ _ _ _ hle)
        (((S.ferry_radWin ..).gc.galois ..).mp (s.rad_relax hy _ _)))
  let U := X w ⊓ S.slot C w (F.restrict hm)
  have sx : S.sp C w p a c U ≤ ker p X Y v w a c := by
    refine le_inf (s.sp_mono _ _ _ _ inf_le_left) (((S.ferry_radWin ..).gc.galois ..).mp ?_)
    exact ((S.ferry_radWin ..).mono
      (s.sp_mono _ _ _ _ inf_le_right)).trans (kill.trans_le bot_le)
  have dis := vv.apart (restrict_le F hm) (restrict_le F hm.compl)
    (.of_forall fun z => by by_cases k : z ∈ M <;> simp [k]) C a b
  have r : rk (Y w) ≤ rk (Y w ⊓ S.slot C w (F.restrict hm)) + rk V := by
    rw [← rk_sup_add_rk_inf]
    unfold V
    rw [split _ hm]
    exact le_add_of_nonneg_right ((rk_emit_bot _).symm.trans_le (rk_mono bot_le))
  refine le_trans ?_ (s.grow i j sx sy (bot_unique
    ((inf_le_inf (s.sp_mono _ _ _ _ inf_le_right)
      (s.sp_mono _ _ _ _ inf_le_right)).trans_eq dis)))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr i)
  unfold U
  linarith only [r]

end Station

namespace Ladder
variable {W : ℝ} {f F : Profile K.G}

/-- Asymptotic richness from lower bounds on all location pieces and on total rank. -/
public theorem rich [LengthComplete R.G] (l : S.Ladder C F X Y W)
    (s : S.Valid) (g : S.Generic)
    (hp : p ∈ S.m.retained) (ha : Arc K p F) (hv : F.mass < v)
    {r : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (lo : ∀ᵐ z ∂K.κ, F z ≠ 0 → c ≤ Real.exp z.1.toAdd)
    (fits : ∀ᶠ w in atTop,
      f.mass + r ≤ rk (X w) - rk (Y w) ∧
      ∀ {M : Set K.Z} (hm : MeasurableSet M),
        (f.restrict hm).mass ≤
          rk (X w ⊓ S.slot C w (F.restrict hm)) - rk (Y w ⊓ S.slot C w (F.restrict hm))) :
    Lens.Rich v (f.moment+c*r) (S.loss C p p X Y) := by
  obtain ⟨d, hd⟩ := s.vivid hp ha
  refine Lens.rich_of_funds (d := d) hc hr ?_
  filter_upwards [eventually_ge_atTop v, eventually_gt_atTop W, hd, fits]
    with w le hw vv fit
  have hs := s.station hp
  refine ⟨fun _ => hs.loss_zero, ?_⟩
  intro a x b t i j ht e
  have h := hv.trans_le le
  have hy := l.lower.rad (s.phase.subset hp) hv le
  let m := Lens.highMask (K := K) t
  have high : ∀ᵐ z ∂K.κ, F.restrict m z ≠ 0 → t < Real.exp z.1.toAdd := by
    refine .of_forall fun z hz => ?_
    by_contra k
    exact hz (by simp [k])
  have h0 := F.mass_nonneg.trans hv.le
  refine le_trans ?_ (hs.grow_mask vv (l.le hw) (l.lower.split h) hy.le i.le j m
    (vv.vanish (restrict_le ..) ht high h0 le (i.le.trans j) e C))
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr i.le)
  unfold Lens.tailFee
  split_ifs with k
  · have he : (F.restrict m).toFun =ᵐ[K.κ] F := by
      rw [Profile.coe_restrict]
      filter_upwards [lo] with z hz
      by_cases n : F z = 0
      · simp [Set.indicator, n]
      exact Set.indicator_of_mem (show z ∈ _ from k.trans_le (hz n)) _
    rw [g.slot_congr (h0.trans le) he,
      inf_eq_left.mpr (l.fits hw), inf_eq_left.mpr (l.lower.le_slot h)]
    exact (add_le_add (mass_le (restrict_le ..)) le_rfl).trans fit.1
  rw [add_zero]
  exact fit.2 _

end Ladder
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
