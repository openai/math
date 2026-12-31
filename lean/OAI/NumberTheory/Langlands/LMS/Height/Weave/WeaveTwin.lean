module

public import OAI.NumberTheory.Langlands.LMS.Height.Weave
public import OAI.NumberTheory.Langlands.LMS.Four
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.LMS.Centered
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variance of blend minus tangent

By independence of lamps across a tensor pair, the blend of bounded inputs and its
linearization at their means have the same mean. Their squared distance equals
product of variances. Replacing each input by average of two tensor copies
therefore shrinks this distance by factor two.

Part of the proof of the height grid rule.
-/

@[expose] public section

noncomputable section

open OAI.Geometry.Langlands

namespace OAI.NumberTheory.Langlands.LMS.Height.Weave

open Set MeasureTheory _root_.Filter

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {G : LMS C} {A B : Row C}

def intercept (v : Bool) (p q : ℝ) : ℝ := if v then p * q else -(p * q)

def margin (v : Bool) (x : G A) (y : G B) : G (A * B) :=
  shift (G.mul (dilate (coef v (rk y)) x) (dilate (coef v (rk x)) y))
    (intercept v (rk x) (rk y))

def twin (x : G A) : G (A * A) := dilate (1/2) (G.mul x x)

def spread (x : G A) : ℝ := dist (shift x (-rk x)) 0 ^ 2

variable [G.Cone]

@[simp] theorem rk_twin (x : G A) : rk (twin x) = rk x := by
  have h := rk_dilate (G.mul x x) (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [G.rk_zero, sub_zero, sub_zero, G.rk_mul] at h
  rw [twin, h]
  ring

theorem twin_shift (x : G A) (s : ℝ) : twin (shift x s) = shift (twin x) s := by
  rw [twin, G.shift_mul_shift, dilate_shift _ (by norm_num), show 1/2*(s+s) = s by ring]
  rfl

theorem twin_mono : Monotone (twin (G := G) (A := A)) :=
  fun _ _ h => BTCone.dilate_mono _ (G.mul_mono h h)

theorem twin_mem {x : G A} (hx : windows x) : windows (twin x) := by
  have hz : twin (0 : G A) = 0 := by simp [twin]
  exact ⟨hz.symm.trans_le (twin_mono hx.1), (twin_mono hx.2).trans_eq (by rw [twin_shift, hz])⟩

theorem spread_twin [G.Pure] (x : G A) : spread (twin x) = spread x / 2 := by
  rw [spread, spread, rk_twin, ← twin_shift]
  have h := G.centered_shift x
  unfold Centered at h
  rw [twin, dist_dilate_zero _ (by norm_num), mul_pow, h]
  ring

variable [RecognitionAPI.{u}]

def joint (v : Bool) (x : G A) (y : G B) : G (A * B) :=
  wave v (G.mul x 0) (G.mul 0 y)

theorem joint_lamp (v : Bool) {x : G A} {y : G B} (hx : IsLamp x) (hy : IsLamp y) :
    joint v x y =
      if v then G.mul x 0 ⊔ G.mul 0 y else G.mul x 0 ⊓ G.mul 0 y :=
  wave_of_lamp v (G.isLamp_mul_zero _ hx) (G.isLamp_zero_mul _ hy)

omit [RecognitionAPI.{u}] [G.Cone] in
theorem windows.row {x : G A} (h : windows x) (B : Row C) :
    windows (G.mul x (0 : G B)) :=
  ⟨(G.mul_zero_zero ..).symm.trans_le (G.mul_mono h.1 le_rfl),
   (G.mul_mono h.2 le_rfl).trans_eq (by rw [G.shift_mul, G.mul_zero_zero])⟩

omit [RecognitionAPI.{u}] [G.Cone] in
theorem windows.column {y : G B} (h : windows y) (A : Row C) :
    windows (G.mul (0 : G A) y) :=
  ⟨(G.mul_zero_zero ..).symm.trans_le (G.mul_mono le_rfl h.1),
   (G.mul_mono le_rfl h.2).trans_eq (by rw [G.mul_shift, G.mul_zero_zero])⟩

theorem integral_dev (x : G A) : ∫ t, t - rk x ∂(board x).law = 0 := by
  have h := ((model_board x).move (-rk x)).mean
  simpa [rk_shift, sub_eq_add_neg] using h.symm

theorem spread_integral (x : G A) : spread x = ∫ t, (t - rk x)^2 ∂(board x).law := by
  rw [spread, ((model_board x).move (-rk x)).dist_sq (Model.zero _)]
  simp only [neg_zero, add_zero, sub_eq_add_neg]

variable [G.Pure]

theorem joint_moments (v : Bool) {x : G A} {y : G B} (hx : windows x) (hy : windows y) :
    rk (joint v x y) = rk (margin v x y) ∧
    dist (margin v x y) (joint v x y) ^ 2 = spread x * spread y := by
  let K := product (board x) (board y)
  have hK : K.law = (board x).law.prod (board y).law := IndepPair.law_tensorGrid ..
  have fx : Model K (G.mul x 0) Prod.fst := (model_board x).row _
  have fy : Model K (G.mul 0 y) Prod.snd := (model_board y).column _
  have f : Model K (joint v x y) (blend v) := fx.waveModel fy _
  let k := fun p : ℝ × ℝ =>
    coef v (rk y)*p.1 + coef v (rk x)*p.2 + intercept v (rk x) (rk y)
  have g : Model K (margin v x y) k :=
    (((model_board x).dil (coef_mem _ (rk_mem hy)).1).productModel
      ((model_board y).dil (coef_mem _ (rk_mem hx)).1)).move _
  let c : ℝ := if v then -1 else 1
  have d : ∀ᵐ p ∂K.law,
      blend v p - k p = c * ((p.1 - rk x) * (p.2 - rk y)) := by
    filter_upwards [fx.ae_mem (hx.row _), fy.ae_mem (hy.column _)] with p hp hq
    rw [show blend v p = raw v p.1 p.2 from blend_of_mem _ hp hq]
    unfold k coef c intercept raw
    split <;> ring
  constructor
  · rw [f.mean, g.mean, ← sub_eq_zero,
      ← integral_sub (f.l1_iff.mp (recognition _ _).l2.l1) (g.l1_iff.mp (recognition _ _).l2.l1),
      integral_congr_ae d, integral_const_mul, hK]
    rw [integral_prod_mul (fun t => t - rk x) (fun t => t - rk y), integral_dev, zero_mul, mul_zero]
  · rw [dist_comm, f.dist_sq g, spread_integral, spread_integral,
      ← integral_prod_mul, ← hK]
    apply integral_congr_ae
    filter_upwards [d] with p dp
    rw [dp, mul_pow, show c^2 = 1 by unfold c; split <;> norm_num, one_mul, mul_pow]

end OAI.NumberTheory.Langlands.LMS.Height.Weave

/-!
# Bi-affine blend on tensor averages

Blend of averaged inputs = average of two suitably permuted copies
of averaged output.
-/

namespace OAI.NumberTheory.Langlands.LMS.Height.Weave

open Langlands

open Set MeasureTheory _root_.Filter

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {G : LMS C} [G.Cone] {A B : Row C}

theorem act_halfMix (e : A.Iso B) (x y : G A) :
    G.act e (halfMix x y) = halfMix (G.act e x) (G.act e y) := by
  rw [halfMix, (G.isometry_act e).dilate (G.act_zero _), (G.isometry_act e).coneAdd (G.act_zero _)]
  rfl

@[simp] theorem twin_zero : twin (0 : G A) = 0 := by
  simp [twin]

theorem four_twin_mul (x : G A) (y : G B) :
    G.act (.four ..) (twin (G.mul x y)) = G.mul (twin x) (twin y) := by
  rw [twin, (G.isometry_act _).dilate (G.act_zero _), G.act_four,
    ← G.mul_dilate]
  rfl

theorem twin_dilate (x : G A) {r : ℝ} (hr : 0 ≤ r) : twin (dilate r x) = dilate r (twin x) := by
  rw [twin, twin, G.mul_dilate, dilate_dilate _ (by norm_num) hr,
    dilate_dilate _ hr (by norm_num), mul_comm _ r]

theorem twin_halfMix (x : G A) :
    twin x = halfMix (G.mul x 0) (G.mul 0 x) := by
  rw [twin, G.mul_eq_coneAdd]
  rfl

theorem margin_twin (v : Bool) {x : G A} {y : G B} (hx : windows x) (hy : windows y) :
    margin v (twin x) (twin y) = G.act (.four ..) (twin (margin v x y)) := by
  rw [margin, margin, rk_twin, rk_twin, twin_shift, G.act_shift, four_twin_mul,
    twin_dilate x (coef_mem _ (rk_mem hy)).1, twin_dilate y (coef_mem _ (rk_mem hx)).1]

theorem blend_half (v : Bool) {a b c d : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
    blend v (1/2 * (a + c), 1/2 * (b + d)) =
    1/2 * (1/2 * (blend v (a, b) + blend v (c, d)) +
      1/2 * (blend v (c, b) + blend v (a, d))) := by
  have h {x y} (p : x ∈ Icc (0 : ℝ) 1) (q : y ∈ Icc (0 : ℝ) 1) :
      1/2 * (x + y) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by norm_num) (add_nonneg p.1 q.1), by linarith [p.2, q.2]⟩
  rw [blend_of_mem v (h ha hc) (h hb hd), blend_of_mem v ha hb, blend_of_mem v hc hd,
    blend_of_mem v hc hb, blend_of_mem v ha hd]
  unfold raw
  split <;> ring

variable [RecognitionAPI.{u}]

def off (v : Bool) (x y : G A) : G (A * A) :=
  halfMix (wave v (G.mul 0 x) (G.mul y 0)) (wave v (G.mul x 0) (G.mul 0 y))

variable [G.Pure]

theorem wave_twin (v : Bool) {x y : G A} (hx : windows x) (hy : windows y) :
    wave v (twin x) (twin y) = halfMix (twin (wave v x y)) (off v x y) := by
  let K := (recognition _ x).pairGrid (recognition _ y)
  have f : Model K x Prod.fst := Score.realizes_fst ..
  have g : Model K y Prod.snd := Score.realizes_snd ..
  have a := f.row K
  have b := g.row K
  have c := f.column K
  have d := g.column K
  rw [twin_halfMix, twin_halfMix, twin_halfMix, mul_wave_zero, mul_zero_wave, off]
  apply ((a.mix c).waveModel (b.mix d) v).ext
    (((a.waveModel b v).mix (c.waveModel d v)).mix ((c.waveModel b v).mix (a.waveModel d v)))
  filter_upwards [a.ae_mem (hx.row _), b.ae_mem (hy.row _),
    c.ae_mem (hx.column _), d.ae_mem (hy.column _)] with p pa pb pc pd
  exact blend_half v pa pb pc pd

omit [G.Pure] in
theorem swapLeft_twin_joint (v : Bool) (x : G A) (y : G B) :
    G.act (.swapLeft A B) (twin (joint v x y)) = off v (G.mul x 0) (G.mul 0 y) := by
  rw [twin_halfMix, joint, mul_wave_zero, mul_zero_wave, act_halfMix, act_wave, act_wave, off,
    ← G.mul_zero_zero A B, G.act_swapLeft, G.act_swapLeft, G.act_swapLeft, G.act_swapLeft]

theorem joint_twin (v : Bool) {x : G A} {y : G B} (hx : windows x) (hy : windows y) :
    joint v (twin x) (twin y) = G.act (.four ..)
      (halfMix (twin (joint v x y)) (G.act (.swapLeft A B) (twin (joint v x y)))) := by
  rw [swapLeft_twin_joint, joint, joint, ← wave_twin _ (hx.row _) (hy.column _),
    act_wave, four_twin_mul, four_twin_mul, twin_zero, twin_zero]

end OAI.NumberTheory.Langlands.LMS.Height.Weave
