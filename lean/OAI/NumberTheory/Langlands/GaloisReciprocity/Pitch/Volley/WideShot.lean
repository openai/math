module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensMove
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Watches
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Fit

/-!
# Wide shot

Putting a concentric volley in a common position. The first lens is
nested inside every lens in this position.

Uses the cross hypothesis on the two remote apertures at the short
duration (sufficient for lens 1), and stability of lens 1 over an
increase of duration.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley

open ArithmeticIntersections Seat

variable {R : Arith} {K : Sky}

theorem twin_box {p : Nat.Primes} {i : ℤ} (hi : i ≠ 0) {x y : Pitch.Box}
    (eq : y.band = x.band.shift (i * logPrime p)) :
    Twin K p i x.profile y.profile := by
  refine ⟨hi, x.band.lo, x.band.hi, x.band.short.trans_lt (bandwidth_lt p),
    Filter.Eventually.of_forall fun z n =>
      ⟨(Watches.box_support x n).1.le,(Watches.box_support x n).2⟩,
    Filter.Eventually.of_forall fun z n => ?_⟩
  have h := Watches.box_support y n
  rw [eq] at h
  exact ⟨h.1.le,h.2⟩

theorem nest_cross_box {k : Seat R K} (law : k.Laws) {p : Nat.Primes}
    (hp : p ∈ k.m.retained) {i : ℤ} (hi : i ≠ 0)
    {x y : Pitch.Box} {d : ℝ} (h : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross p i x y 0 d)
    (C : R.Bundle) :
    k.Nests C p (-d) 0 y.profile x.profile := by
  apply law.nests_cross C hp (twin_box hi h.band).flip
  intro e
  refine .of_forall fun z hz => ?_
  have hy := Watches.box_support y hz
  have hx : (k.hop p (-i) e z).1.toAdd ∈ x.band.region := by
    rw [hop_time, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
    rw [h.band] at hy
    exact ⟨lt_sub_iff_add_lt.mpr hy.1, sub_le_iff_le_add.mpr hy.2⟩
  rw [Box.profile_apply, ite_eq_left hx, Box.profile_apply, ite_eq_left hy, rate,
    ← mul_assoc, ← hop_time k p (-i) e z, zero_sub, neg_neg]
  have hd := h.bound
  rw [crossDepth, sub_zero] at hd
  apply hd.trans
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sub_nonneg.mpr h.age.le) (logPrime_pos p).le)
  rw [min_comm x.band.lower, FBand.lower, FBand.lower, ← Real.exp_monotone.map_min]
  exact Real.exp_le_exp.mpr (min_le_min hy.1.le hx.1.le)

variable (v : Volley) (k : Seat R K)

theorem tall (e : k.P.Eval v.p) :
    k.Tall v.p (v.shot 1).index e v.center.profile (v.target 1).profile v.duration := by
  refine .of_forall fun z hx hy => ?_
  have a := Watches.box_support v.center hx
  have b := Watches.box_support (v.target 1) hy
  rw [Box.profile_apply, ite_eq_left a, Box.profile_apply, ite_eq_left b,
    rate, duration, ← mul_assoc, ← hop_time k v.p (v.shot 1).index e z]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg (add_pos v.center.pos (v.target 1).pos).le v.log_pos.le)
  rw [Volley.band]
  split
  · exact (min_le_right ..).trans b.2
  · exact (min_le_left ..).trans a.2

structure Positioned (w t : ℝ) : Prop extends v.Concentric where
  shot {j} : 1 ≤ j → j ≤ v.n →
    (v.shot j).Setting k .low (v.start K) (v.remote K j) w t
  le : v.duration ≤ t

open Filter

variable {v k}

theorem Concentric.position (h : v.Concentric) (val : k.Valid) (hp : K.good v.p) :
    ∃ w t, v.Positioned k w t := by
  let J := Set.Icc 1 v.n
  let goal (w t) (j : J) := (v.shot j).Setting k .low (v.start K) (v.remote K j) w t
  have hit : ∀ᶠ w in atTop, ∀ j, ∀ᶠ t in atTop, goal w t j := by
    refine eventually_all.mpr fun j => Shot.Aims.eventually_wide ?_
    exact val.aims (d := v.shot j) (X := v.start K) (Y := v.remote K j)
      ⟨hp,j.2.1⟩ (box_short ..) (box_short ..)
      ((h.area K j.2.1 j.2.2).trans_ne (v.area_pos j).ne')
  obtain ⟨w, s⟩ := hit.exists
  obtain ⟨t, le, a⟩ := ((eventually_ge_atTop v.duration).and (eventually_all.mpr s)).exists
  exact ⟨w,t,h,fun hj hu => a ⟨_,hj,hu⟩, le⟩

namespace Positioned

variable {w t : ℝ} (h : v.Positioned k w t)

include h

theorem first : (v.shot 1).Setting k .low (v.start K) (v.remote K 1) w t :=
  h.shot le_rfl h.one

theorem brief : (v.shot 1).Setting k .low (v.start K) (v.remote K 1) w v.duration :=
  ⟨h.first.aims, h.first.broad, v.duration_pos.le, v.tall k⟩

theorem nest (law : k.Laws) {j} (hj : 2 ≤ j) (hu : j ≤ v.n) (C : R.Bundle) :
    k.lens C w v.p (-t) 0 (v.start K).thick (v.remote K 1).thick ≤
      k.lens C w v.p (-t) 0 (v.start K).thick (v.remote K j).thick := by
  have hp : v.p ∈ k.m.retained := h.first.retained law
  have n := nest_cross_box law hp (by unfold pitch; split <;> omega) (h.cross hj hu) C
  have e : k.slide C w v.p (-v.duration) 0 (-t) 0
      (k.lens C w v.p (-v.duration) 0 (v.start K).thick (v.remote K 1).thick) =
        k.lens C w v.p (-t) 0 (v.start K).thick (v.remote K 1).thick :=
    h.brief.slide_lens law C h.le
  refine le_inf inf_le_left ?_
  rw [← e]
  exact le_trans ((k.ferry_slide ..).mono (inf_le_right.trans
    (law.of_nests hp n h.first.broad_right.le
      (h.shot (by omega) hu).broad_right.le)))
    ((law.station hp).slide_aper_le _ _ (neg_le_neg h.le) _ _)

end Positioned
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley
