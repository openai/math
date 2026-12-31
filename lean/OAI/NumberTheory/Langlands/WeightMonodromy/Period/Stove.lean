module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Loom
public import OAI.NumberTheory.Langlands.SplitCommute
public import OAI.NumberTheory.Langlands.EN.Em.Lattice

import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Boil
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Boiling from a width-one emitter experiment

Only one unit strength is needed for the Hermite transfer. The horizontal
stencil is heated at strength one and its smoothed reading compared to a
linear combination of output and kernel directions. This file deduces the
metric heat inequalities `Boils` from an **order sandwich at width one**.

We use a nested-temperature interpolation to describe the heated point:
hotter on a smaller summand q, ambient unitary temperature (or shorter)
on a containing summand p. Its smoothing interpolates exactly by telescoping
ordered distance bounds. This avoids complements and products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open EN

variable {X R : Type} [MetricSpace X] [Zero X] [Ring R]
  {K : LabelKit} {G : Geo K} [EmCore G] {A : ALab K}

/-- Ingredients from a horizontal reading scene; fixed smoothing scale. -/
structure Stove (B : SplitBook R X) (v : X) (A : ALab K) (G : Geo K) [EmCore G] where
  pole : R → ℝ → Em G A
  smooth : Em G A → X
  vert : ∀ {i}, IsIdempotentElem i → ConeParallel (B.pos i) (B.neg i) v
  contract (x y) : dist (smooth x) (smooth y) ≤ dist x y
  ray : ∀ {i}, IsIdempotentElem i → ∀ {t}, 0 ≤ t →
    smooth (pole i t) = coneAdd v (dilate t (B.pos i))
  mass : ∀ {i}, IsIdempotentElem i → ∀ {t}, 0 ≤ t → rk (pole i t) = t * B.rk i
  range : ∀ {i}, IsIdempotentElem i → ∀ {t}, 0 ≤ t →
    pole i t ∈ Set.Icc 0 (shift 0 t)
  mono : ∀ {q p}, SubIdem q p → ∀ {s t}, 0 ≤ s → s ≤ t → pole q s ≤ pole p t
  layer : ∀ {i}, IsIdempotentElem i → ∀ {s t}, 0 ≤ s → s ≤ t →
    pole i t ≤ shift (pole i s) (t-s)

namespace Stove

open Langlands

variable [CAT0Cone X] {B : SplitBook R X} {v : X} (S : Stove B v A G)
  {i j p q g : R} {d t : ℝ}

private lemma saturated (x y z : X) {a b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ t) (ht : 0 < t)
    (left : dist x z ^ 2 ≤ d * a)
    (right : dist y z ^ 2 ≤ (t-d) * b)
    (total : dist x y ^ 2 = t * (a+b)) :
    z = interp x y (d/t) := by
  have h := div_nonneg hd ht.le
  have k := (div_le_one ht).mpr hd'
  have k' := sub_nonneg.mpr k
  symm
  apply dist_eq_zero.mp
  suffices dist (interp x y (d/t)) z ^ 2 ≤ 0 by nlinarith
  refine (dist_interp_sq_le x y z h k).trans ?_
  grw [left,right]
  rw [total]
  field_simp
  exact le_of_eq (by ring)

private lemma pair_sub (B : SplitBook R X) (h : SubIdem q p) :
    pairing (B.pos q) (B.pos p) = B.rk q := by
  have add := B.pos_orth h.orth
  rw [add_sub_cancel] at add
  rw [add, pairing_comm, pairing_coneAdd_left, B.pos_self h.left.vreg]
  rw [(B.pos_transverse h.sub h.left.vreg h.orth.rev).left, add_zero]

lemma nested (h : SubIdem q p) (hd : 0 ≤ d) (hd' : d ≤ t) (ht : 0 < t) :
    S.smooth (S.pole q t ⊔ S.pole p d) =
    coneAdd v (coneAdd (dilate (t-d) (B.pos q)) (dilate d (B.pos p))) := by
  let u := S.pole q t
  let w := S.pole p t
  let y := u ⊔ S.pole p d
  let Q := dilate t (B.pos q)
  let P := dilate t (B.pos p)
  have hΔ : 0 ≤ t - d := by linarith
  have f : FlatTriangle Q P v := by
    have iq := B.pos_parallel h.left h.right h.commute
    exact (((iq.flat (S.vert h.left)).swap_right.swap_left).dilate_left t).dilate_middle t
  have dl : dist u y ^ 2 ≤ d * (rk y - rk u) := by
    refine Em.ordered_sq hd le_sup_left (sup_le ?_ ?_)
    · simpa only [BT.shift_zero] using BT.shift_mono (le_refl u) hd
    · exact (S.range h.right hd).2.trans (BT.shift_mono (S.range h.left ht.le).1 le_rfl)
  have dr : dist w y ^ 2 ≤ (t-d)*(rk w-rk y) := by
    rw [dist_comm]
    refine Em.ordered_sq hΔ (sup_le (S.mono h ht.le le_rfl)
      (S.mono (.refl h.right) hd hd')) ?_
    exact (S.layer h.right hd hd').trans (BT.shift_mono le_sup_right le_rfl)
  have us : S.smooth u = coneAdd Q v := (S.ray h.left ht.le).trans (coneAdd_comm ..)
  have ws : S.smooth w = coneAdd P v := (S.ray h.right ht.le).trans (coneAdd_comm ..)
  have ds : dist (S.smooth u) (S.smooth w) ^ 2 = t * (rk y - rk u + (rk w - rk y)) := by
    rw [us, ws, f.dist_coneAdd, dist_dilate _ _ ht.le, mul_pow, dist_sq_eq, pair_sub B h,
        B.pos_norm h.left.vreg,B.pos_norm h.right.vreg,
        S.mass h.left ht.le, S.mass h.right ht.le]
    ring
  have K (x) := pow_le_pow_left₀ dist_nonneg (S.contract x y) 2
  have eq := saturated _ _ _ hd hd' ht ((K _).trans dl) ((K _).trans dr) ds
  rw [eq,us,ws]
  have pos := div_nonneg hd ht.le
  have le := (div_le_one ht).mpr hd'
  have eq2 := f.interp_redistribute zero_le_one zero_le_one pos le
  rw [show (1 - d / t) * 1 + d/t * 1 = 1 by ring, one_dilate] at eq2
  rw [eq2, interp_eq_sector _ _ pos le, sector, dilate_dilate _ (by linarith) ht.le,
      dilate_dilate _ pos ht.le, sub_mul, div_mul_cancel₀ d ht.ne', one_mul]
  exact coneAdd_comm ..

variable {k l D : ℝ}

/-- The two temperatures can be viewed as baseline on i, extra k
on q within i, and d on j. -/
private lemma warmth (h : OrthIdem i j) (hq : SubIdem q i)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hk : 0 ≤ k) (hcase : d = 1 ∨ q = i) :
    S.smooth (S.pole q (1+k) ⊔ S.pole (i+j) d) =
    coneAdd v (coneAdd (coneAdd (B.pos i) (dilate k (B.pos q))) (dilate d (B.pos j))) := by
  rw [S.nested (hq.trans h.subLeft) hd (by linarith) (by positivity), B.pos_orth h,
    dilate_coneAdd _ _ hd]
  have f : FlatTriangle (B.pos q) (B.pos i) (B.pos j) :=
    (B.pos_parallel h.right hq.left (h.of_sub hq).symm.commute).flat
      (B.pos_parallel h.right h.left h.symm.commute)
  rw [← (((f.dilate_left _).dilate_middle _).dilate_right _).assoc]
  congr 2
  rcases hcase with rfl|rfl
  · rw [one_dilate, show (1:ℝ)+k-1=k by ring, coneAdd_comm]
  have plus (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
      coneAdd (dilate r x) (dilate s x) = dilate (r+s) x := by
    simpa using coneAdd_flow 0 x hr hs
  rw [plus _ _ (by linarith) hd, sub_add_cancel, ← plus _ _ zero_le_one hk, one_dilate]

/-- Heat at unit time. At source take d=1, q the full kernel-direction,
k=1. At target take d=1/l, q=i, k=1-d. -/
lemma boils (h : OrthIdem i j) (hq : SubIdem q i)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hk : 0 ≤ k) (hk1 : k ≤ 1) (hcase : d = 1 ∨ q = i)
    (mi : B.rk i = l) (mj : d * B.rk j = 1) (mq : k * B.rk q = l - 1)
    (g : R) (hg : IsIdempotentElem g) (mg : B.rk g = l)
    (low : S.pole q k ≤ S.pole g 1)
    (high : S.pole g 1 ≤ S.pole q (1+k) ⊔ S.pole (i+j) d)
    (hD : 0 ≤ D) :
    Loom.Boils l D v (B.pos i) (B.pos g) (dilate k (B.pos q)) (dilate d (B.pos j)) := by
  have t : 0 ≤ 1 + k := by positivity
  let Y := S.pole q (1+k) ⊔ S.pole (i+j) d
  let z := coneAdd (B.pos i) (dilate k (B.pos q))
  let y := coneAdd z (dilate d (B.pos j))
  have jz : ConeTransverse (B.pos j) (B.neg j) z :=
    (B.pos_transverse h.right h.left.vreg h.rev).add
      ((B.pos_transverse h.right hq.left.vreg (h.of_sub hq).rev).smul k)
  have eq :
      Loom.warm v (B.pos i) (dilate k (B.pos q)) (dilate d (B.pos j)) =
      coneAdd v y :=
    (((S.vert h.right).flat jz.parallel).dilate_right d).assoc
  constructor
  · have mY : rk Y ≤ 2*l := by
      have hm := rk_mono (le_inf
        (S.mono (.refl hq.left) hd (show d ≤ 1+k by linarith))
        (S.mono (hq.trans h.subLeft) hd le_rfl))
      rw [S.mass hq.left hd] at hm
      have e := rk_sup_add_rk_inf (S.pole q (1+k)) (S.pole (i+j) d)
      rw [S.mass hq.left t, S.mass h.add hd, B.rk_orth h, mi] at e
      dsimp [Y] at *
      rcases hcase with rfl | rfl
      · linarith
      · rw [mi] at hm mq e
        linarith
    have upper : Y ≤ shift (S.pole g 1) 1 := by
      apply sup_le
      · refine (S.layer hq.left hk (by linarith)).trans (BT.shift_mono low ?_)
        linarith
      · exact (S.range h.add hd).2.trans (BT.shift_mono (S.range hg zero_le_one).1 hd1)
    have e := Em.ordered_sq zero_le_one high upper
    rw [S.mass hg zero_le_one, mg, one_mul, one_mul] at e
    have ry : S.smooth Y = coneAdd v y := S.warmth h hq hd hd1 hk hcase
    have rg := S.ray hg zero_le_one
    rw [one_dilate] at rg
    rw [eq, ← ry, ← rg]
    exact (pow_le_pow_left₀ dist_nonneg (S.contract _ _) 2).trans
      (e.trans (by linarith))
  · refine Loom.boil_far y eq ((B.pos_self h.left.vreg).trans mi) ?_ ?_ hD
    · rw [pairing_coneAdd_self, pairing_dilate _ _ hd, pairing_dilate_right _ _ hd,
          B.pos_self h.right.vreg,mj,pairing_dilate_right _ _ hd,jz.left,
          pairing_coneAdd_self,pairing_dilate _ _ hk,pairing_dilate_right _ _ hk,
          pairing_dilate_right _ _ hk,B.pos_self hq.left.vreg,B.pos_self h.left.vreg, mi, mq,
          pairing_comm,pair_sub B hq,mq]
      have nl : 0 ≤ l-1 := mq ▸ mul_nonneg hk (B.rk_nonneg hq.left.vreg)
      linarith [mul_le_mul_of_nonneg_right hk1 nl]
    · refine le_trans ?_ (pairing_coneAdd_ge _ _ _)
      rw [pairing_coneAdd_left, B.pos_self h.left.vreg, mi,
        pairing_dilate_right _ _ hk,pairing_comm,pair_sub B hq,mq,
        pairing_dilate _ _ hd,(B.pos_transverse h.left h.right.vreg h.mul).left]
      linarith

end Stove

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
