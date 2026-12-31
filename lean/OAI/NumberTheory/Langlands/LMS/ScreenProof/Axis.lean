module

public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.LMS.Solar.Flow
public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.Tits.TitsShift
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.LMS.Centered
import Mathlib.Tactic.FieldSimp

/-!
# Flat-sector calculations for rebasing

We detect the flat sector condition by saturation of both solar charges.
Exact flow transport in this case follows from the ray shift inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}

structure Axis (S : Stage C n) extends S.G.Section where
  centered (A) : S.G.Centered (val A)
  d (A) : S.ht.d (val A) = 0

instance {S : Stage C n} : CoeFun (Axis S) (fun _ => ∀ A, S.G A) := ⟨fun a => a.val⟩

variable {A : Row C}

namespace Sector

variable {G L : LMS C} (R : G.Solar L)

def Pays (x y : G A) : Prop :=
  ∀ t, 0 ≤ t → R.J x (R (dilate t y)) = t * pairing x y

variable [G.Cone] [JTheory.{0}]

lemma slope (x y : G A) :
    Tendsto (fun t => R.J x (R (dilate t y)) / t) atTop
      (𝓝 (pairing (R.dir x) (R.dir y))) := by
  have := ((R.dir x).tendsto_pairing (R.dir y) 0).neg
  simpa only [neg_neg, R.laws.dir_ray, R.laws.J_eq, neg_div] using this

lemma pays_of_flat {x y : G A}
    (angle : pairing (R.dir x) (R.dir y) = pairing x y)
    (flat : ∀ {s t r : ℝ}, 0 ≤ s → 0 ≤ t → 0 ≤ r →
      dist (R (dilate (r*s) x)) (R (dilate (r*t) y)) =
        r * dist (R (dilate s x)) (R (dilate t y))) :
    Pays R x y := by
  have scale (r : ℝ) (hr : 0 < r) :
      R.J x (R (dilate r y)) / r = R.J x (R y) := by
    refine tendsto_nhds_unique (((R.laws.J_seq x (R (dilate r y))).comp
      (tendsto_id.const_mul_atTop hr)).div_const r) ?_
    refine (R.laws.J_seq x (R y)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have f := flat hs.le zero_le_one hr.le
    rw [mul_one, one_dilate] at f
    dsimp only [Function.comp_apply, id_eq]
    rw [f]
    field_simp
  have h := tendsto_nhds_unique (slope R x y)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun r hr => (scale r hr).symm))
  rw [angle] at h
  intro t ht
  rcases ht.eq_or_lt with z|p
  · have zero : R (0 : G A) = 0 := dist_eq_zero.mp ((R.dist_zero _).trans (dist_self _))
    rw [← z, zero_dilate, zero, R.laws.J_zero_right, zero_mul]
  rw [h, ← scale t p, mul_div_cancel₀ _ p.ne']

variable {R}

lemma Pays.angle {x y : G A} (h : Pays R x y) :
    pairing (R.dir x) (R.dir y) = pairing x y := by
  refine tendsto_nhds_unique (slope R x y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [h t ht.le, mul_div_cancel_left₀ _ ht.ne']

lemma Pays.offset {x y : G A} (h : Pays R x y)
    {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    R.flow x (R (dilate (t+r*s) y)) s =
      R.flow (coneAdd x (dilate r y)) (R (dilate t y)) s := by
  have cc := R.laws.dir_cone A
  have nd := R.laws.dir_norm (dilate r y)
  have ang : pairing (R.dir x) (R.dir (dilate r y)) = pairing x (dilate r y) := by
    rw [cc.map_dilate, pairing_dilate_right _ _ hr, pairing_dilate_right _ _ hr, h.angle]
  have rs := mul_nonneg hr hs
  unfold Solar.flow
  rw [cc.map_coneAdd nd ang, cc.map_dilate]
  have sq := (R.dir x).ray_shift_sq (R.dir y) ((R.dir y).ray 0 t) hs hr
  rw [(R.dir y).ray_ray 0 ht rs, ← (R.dir x).busemann_sub 0, R.laws.dir_ray,
    R.laws.dir_ray, h.angle] at sq
  have val {a} (ha : 0 ≤ a) :
      (R.dir x).busemann 0 (R (dilate a y)) = -(a * pairing x y) := by
    rw [← h a ha, R.laws.J_eq, neg_neg]
  rw [val (add_nonneg ht rs), val ht] at sq
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  exact (sq.trans_eq (by ring)).antisymm (sq_nonneg _)

lemma Pays.ride {x y : G A} (h : Pays R x y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    R.flow x (R (dilate t y)) s = R (coneAdd (dilate s x) (dilate t y)) := by
  rcases hs.eq_or_lt with z|p
  · simp [← z, Solar.flow]
  have zero : R (0 : G A) = 0 := dist_eq_zero.mp ((R.dist_zero _).trans (dist_self _))
  have k := div_nonneg ht hs
  have := h.offset hs (le_refl 0) k
  rw [zero_add, div_mul_cancel₀ _ p.ne', zero_dilate, zero] at this
  rw [this, Solar.flow, R.laws.dir_ray, dilate_coneAdd _ _ hs,
    dilate_dilate _ hs k, mul_div_cancel₀ _ p.ne']

end Sector

namespace Axis

variable {S : Stage C n} (D : Axis S)

def Flat (x : S.G A) : Prop :=
  ∀ p, Sector.Pays (S.sun p) x (D A) ∧ Sector.Pays (S.sun p) (D A) x

def Commute (x : S.G A) : Prop :=
  ∀ p {s t : ℝ}, 0 ≤ s → 0 ≤ t →
    (S.sun p).flow x (S.sun p (dilate t (D A))) s =
      (S.sun p).flow (D A) (S.sun p (dilate s x)) t

section
variable {D} [JTheory.{0}] {x : S.G A}

lemma Flat.comm (h : D.Flat x) : D.Commute x := by
  intro p s t hs ht
  rw [(h p).1.ride hs ht, (h p).2.ride ht hs, coneAdd_comm]

lemma Flat.heat (h : D.Flat x) (p) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    S.sun p (dilate s (coneAdd x (dilate r (D A)))) =
      (S.sun p).flow (D A) (S.sun p (dilate s x)) (r*s) := by
  rw [(h p).2.ride (mul_nonneg hr hs) hs, dilate_coneAdd _ _ hs,
    dilate_dilate _ hs hr, coneAdd_comm, mul_comm]

lemma Flat.shift (h : D.Flat x) {r : ℝ} (hr : 0 ≤ r) :
    D.Commute (coneAdd x (dilate r (D A))) := by
  intro p s t hs ht
  have z := mul_nonneg hr hs
  rw [h.heat p hs hr, ← (h p).1.offset hs ht hr,
    h.comm p hs (add_nonneg ht z)]
  unfold Solar.flow
  rw [Tits.ray_ray _ _ z ht, add_comm]

end

lemma d_dilate {x : S.G A} (hx : S.ht.d x = 0) {t : ℝ} (ht : 0 ≤ t) :
    S.ht.d (dilate t x) = 0 := by
  rw [S.ht.d_dilate x ht, hx, mul_zero]

variable [JTheory.{0}] [HaveHeight.{0,0}]

omit [JTheory] in
private lemma budget {x y : S.G A} {c : ℝ} (hx : S.ht.h x ≤ c)
    (hy : S.ht.d y = 0) (i) :
    (S.R i).J x (S.R i y) ≤ pairing x y + c / n i := by
  rw [← sub_le_iff_le_add', le_div_iff₀' (S.pos i), ← EReal.coe_le_coe_iff]
  simpa using (S.ht.laws.support S.neutral S.pos {i} x hy).trans hx

omit [HaveHeight.{0,0}] in
lemma gen_pays (x y : S.G A) : Sector.Pays (S.sun .gen) x y := by
  intro t ht
  rw [(S.sun .gen).laws.J_of_cone, S.sun_gen, S.sun_gen, pairing_dilate_right _ _ ht]

private lemma pays_zero {x y : S.G A} (hx : S.ht.d x = 0) (hy : S.ht.d y = 0) (p) :
    Sector.Pays (S.sun p) x y := by
  cases p with
  | gen => exact gen_pays x y
  | loc i =>
    intro t ht
    have hz : S.ht.h x ≤ ((0 : ℝ) : EReal) := by simp [Height.h, hx]
    rw [← pairing_dilate_right _ _ ht]
    apply le_antisymm _ ((S.R i).laws.pairing_le ..)
    simpa only [zero_div, add_zero] using budget hz (d_dilate hy ht) i

lemma flat_zero {x : S.G A} (hx : S.ht.d x = 0) : D.Flat x :=
  fun p => ⟨pays_zero hx (D.d _) p, pays_zero (D.d _) hx p⟩

private lemma angle {x y : S.G A} {c : ℝ} (hx : S.ht.h x ≤ c)
    (hy : S.ht.d y = 0) (i) :
    pairing ((S.R i).dir x) ((S.R i).dir y) = pairing x y := by
  refine tendsto_nhds_unique (Sector.slope (S.R i) x y) ?_
  have lim : Tendsto (fun t => pairing x y + c / n i / t) atTop (𝓝 (pairing x y)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add (pairing x y)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [le_div_iff₀' ht, ← pairing_dilate_right _ _ ht.le]
    exact (S.R i).laws.pairing_le ..
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_le_iff₀' ht, mul_add, mul_div_cancel₀ _ ht.ne',
      ← pairing_dilate_right _ _ ht.le]
    exact budget hx (d_dilate hy ht.le) i

lemma flat_of_homogeneous {x : S.G A} {c : ℝ} (hx : S.ht.h x ≤ c)
    (h : ∀ (i) {s t r : ℝ}, 0 ≤ s → 0 ≤ t → 0 ≤ r →
      dist (S.R i (dilate (r*s) x)) (S.R i (dilate (r*t) (D A))) =
        r * dist (S.R i (dilate s x)) (S.R i (dilate t (D A)))) :
    D.Flat x := by
  intro p
  cases p with
  | gen => exact ⟨gen_pays _ _, gen_pays _ _⟩
  | loc i =>
    have a := angle hx (D.d A) i
    refine ⟨Sector.pays_of_flat (S.R i) a (h i),
      Sector.pays_of_flat (S.R i) (by rw [pairing_comm, a, pairing_comm]) ?_⟩
    intro s t r hs ht hr
    rw [dist_comm, h i ht hs hr, dist_comm]

end Axis
end OAI.NumberTheory.Langlands.LMS.ScreenProof
