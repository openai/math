module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
public import OAI.NumberTheory.Langlands.LMS.LampOps
public import OAI.NumberTheory.Langlands.RecognitionLevel
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Level sets in a cone system

Level formulas for the recognition of sums, actions, cylinders, tensor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open Filter _root_.Topology

variable {C : Ac} [Tensor C] [Rows C] (G : LMS C) {A B : Row C}

variable [∀ D, LampOK (G D)] [∀ D, Recognized (G D)]

theorem recognition_act (e : A.Iso B) (x : G A) :
    (recognition _ (G.act e x)).toScore = (G.lampActHom e).mapScore (recognition _ x) :=
  scanLamp_naturality _ _ (fun _ => rfl) (G.act_shift e) (G.act_inf e) (G.act_sup e) x

theorem recognition_mul_zero (B : Row C) (x : G A) :
    (recognition _ (G.mul x (0 : G B))).toScore =
      (G.lampCylHom A B).mapScore (recognition _ x) :=
  scanLamp_naturality (fun x => G.mul x 0) _ (fun _ => rfl) (fun x => G.shift_mul x 0)
    (fun x y => G.mul_inf_left x y 0) (fun x y => G.mul_sup_left x y 0) x

theorem recognition_zero_mul (A : Row C) (y : G B) :
    (recognition _ (G.mul (0 : G A) y)).toScore =
      (G.lampLCylHom A B).mapScore (recognition _ y) :=
  scanLamp_naturality (G.mul 0) _ (fun _ => rfl) (G.mul_shift 0)
    (G.mul_inf_right 0) (G.mul_sup_right 0) y

theorem lampSum_ge_le (h : A.Same B) (x : G A) (y : G B) (t : ℝ) :
    G.lampSum h ((recognition _ x).ge t) ((recognition _ y).ge t) ≤
      (recognition _ (G.sum h x y)).ge t := by
  rw [le_recognition_ge, val_lampSum, ← G.sum_zero_zero h, ← G.sum_shift,
    ← G.sum_shift, ← G.sum_sup]
  exact G.sum_mono h ((le_recognition_ge ..).mp le_rfl) ((le_recognition_ge ..).mp le_rfl)

theorem gt_le_lampSum (h : A.Same B) (x : G A) (y : G B) (t : ℝ) :
    (recognition _ (G.sum h x y)).gt t ≤
      G.lampSum h ((recognition _ x).gt t) ((recognition _ y).gt t) := by
  rw [recognition_gt_le, val_lampSum, ← G.sum_zero_zero h, ← G.sum_shift,
    ← G.sum_shift, ← G.sum_inf]
  exact G.sum_mono h ((recognition_gt_le ..).mp le_rfl) ((recognition_gt_le ..).mp le_rfl)

private theorem tendsto_gt (x : G A) (t : ℝ) :
    Tendsto (fun s => rk ((recognition _ x).gt s)) (𝓝[<] t)
      (𝓝 (rk ((recognition _ x).ge t))) := by
  let := Ranked.metricSpace (Lamp (G A))
  exact continuous_rk.continuousAt.tendsto.comp ((recognition _ x).tendsto_gt_left t)

private theorem tendsto_ge (x : G A) (t : ℝ) :
    Tendsto (fun s => rk ((recognition _ x).ge s)) (𝓝[>] t)
      (𝓝 (rk ((recognition _ x).gt t))) := by
  let := Ranked.metricSpace (Lamp (G A))
  exact continuous_rk.continuousAt.tendsto.comp ((recognition _ x).tendsto_ge_right t)

theorem ge_recognition_sum (h : A.Same B) (x : G A) (y : G B) (t : ℝ) :
    (recognition _ (G.sum h x y)).ge t =
      G.lampSum h ((recognition _ x).ge t) ((recognition _ y).ge t) := by
  refine (eq_of_le_of_rk_ge (G.lampSum_ge_le h x y t) ?_).symm
  apply le_of_mul_le_mul_left _ h.sum.dim_pos
  rw [G.rk_lampSum]
  apply le_of_tendsto_of_tendsto' ((G.tendsto_gt ..).const_mul _)
    (((G.tendsto_gt ..).const_mul _).add ((G.tendsto_gt ..).const_mul _))
  intro s
  rw [← G.rk_lampSum h]
  exact mul_le_mul_of_nonneg_left (rk_mono (G.gt_le_lampSum ..)) h.sum.dim_pos.le

theorem gt_recognition_sum (h : A.Same B) (x : G A) (y : G B) (t : ℝ) :
    (recognition _ (G.sum h x y)).gt t =
      G.lampSum h ((recognition _ x).gt t) ((recognition _ y).gt t) := by
  refine eq_of_le_of_rk_ge (G.gt_le_lampSum h x y t) ?_
  apply le_of_mul_le_mul_left _ h.sum.dim_pos
  rw [G.rk_lampSum]
  apply le_of_tendsto_of_tendsto'
    (((G.tendsto_ge ..).const_mul _).add ((G.tendsto_ge ..).const_mul _))
    ((G.tendsto_ge ..).const_mul _)
  intro s
  rw [← G.rk_lampSum h, G.ge_recognition_sum]

variable [G.Pure]

theorem rk_lamp_rect (a : Lamp (G A)) (b : Lamp (G B)) :
    rk (G.lampCyl B a ⊓ G.lampLCyl A b) = rk a * rk b := by
  rw [← pairing_lamp, val_lampCyl, val_lampLCyl, ← cross_eq_pairing,
    cross_eq_of_pure, rk_lamp_val, rk_lamp_val]

def lampPair (A B : Row C) : IndepPair (Lamp (G A)) (Lamp (G B)) (Lamp (G (A * B))) where
  left := (G.lampCylHom A B).toBoundedLatticeHom
  right := (G.lampLCylHom A B).toBoundedLatticeHom
  rk_inf := G.rk_lamp_rect

@[simp] theorem lampPair_left (a : Lamp (G A)) :
    (G.lampPair A B).left a = G.lampCyl B a := rfl

@[simp] theorem lampPair_right (b : Lamp (G B)) :
    (G.lampPair A B).right b = G.lampLCyl A b := rfl

theorem recognition_mul [G.Cone] (x : G A) (y : G B) :
    (recognition _ (G.mul x y)).toScore =
    (G.lampPair A B).tensor (recognition _ x) (recognition _ y) := by
  rw [G.mul_eq_coneAdd, recognition_coneAdd, Score2.toScore_add, recognition_mul_zero,
    recognition_zero_mul]
  rfl

end OAI.NumberTheory.Langlands.LMS
