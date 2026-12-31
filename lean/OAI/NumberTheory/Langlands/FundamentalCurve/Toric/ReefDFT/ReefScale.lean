module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefRow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.JetMat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ArcWall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Width
public import OAI.NumberTheory.Langlands.OC.TameBasic

/-!
# Matrix estimates at the scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace ReefDFT

open OC Filter Polynomial

def rise (s : Scale) (A t : ℝ) {R : Type} [CommRing R] (z : R) :
    Mat (line s t) (line s A) R :=
  fun _ => inject _ _ z 1

variable (s : Scale) {A t b : ℝ}

private lemma mist (hA : 0 ≤ A) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (r : ℝ) (hr : spray A t b < r) :
    ∀ᶠ i in s.U, ∀ j : Fin (wid s i t),
      wid s i A * Real.exp (-b) + j.val*b ≤ r * s.K i := by
  have h := ((wid_tends s ht).mul_const b).add
    ((wid_tends s hA).mul_const (Real.exp (-b)))
  filter_upwards [h.eventually (gt_mem_nhds hr)] with i hi j
  change _ + _ < r at hi
  have hp : (0:ℝ) < s.K i := by exact_mod_cast s.K_pos i
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hp] at hi
  apply le_trans _ hi.le
  rw [add_comm]
  gcongr
  exact j.isLt.le

lemma rise_norm {z : ℂ} (hz : ‖z‖ = 1) (hA : 0 ≤ A) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (rise s A t z).AtMost (spray A t b) := by
  intro r hr
  filter_upwards [mist s hA ht hb r hr] with i hi y x
  rw [rise, inject, Matrix.of_apply, one_mul]
  refine (jet_norm z hz b _ _).trans (Real.exp_le_exp.mpr (le_trans ?_ (hi x)))
  gcongr
  exact y.isLt.le

def breadth (A : ℝ) (m : ℕ) := (A - 2*m) / m

variable {m : ℕ}

lemma room_ev (hm : 0 < m) (hA : 2*(m:ℝ) ≤ A) :
    ∀ᶠ i in s.U, Room (wid s i A) (s.K i) m (wid s i (breadth A m)) := by
  have hd : 0 ≤ breadth A m := div_nonneg (by linarith) (by positivity)
  have e : m * breadth A m + ↑(2*m) = A := by
    unfold breadth
    push_cast
    field_simp
    ring
  filter_upwards [wid_add s (mul_nonneg (Nat.cast_nonneg m) hd) (Nat.cast_nonneg (2*m)),
    wid_mul_nat s hd m, wid_nat s (2*m)] with i h h₁ h₂
  rw [e, h₁, h₂] at h
  unfold Room base startAt
  rw [h]
  have := Nat.mul_le_mul_right (s.K i) (Nat.sub_le m 1)
  linarith

def rwMtx (A : ℝ) (q : Fin m) : Mat (line s A) (line s (breadth A m)) ℂ :=
  fun i => row _ (s.K i) _ q

def bkMtx (A : ℝ) (q : Fin m) : Mat (line s (breadth A m)) (line s A) ℂ :=
  fun i => back _ (s.K i) _ q

lemma rw_norm (A) (q : Fin m) : (rwMtx s A q).AtMost 0 :=
  .of_bounded 1 (.of_forall fun _ _ _ => row_norm ..)

lemma bk_norm (A) (q : Fin m) : (bkMtx s A q).AtMost 0 :=
  .of_bounded 1 (.of_forall fun _ _ _ => back_norm ..)

lemma bk_rw (hA : 2*(m:ℝ) ≤ A) (q r : Fin m) :
    ∀ᶠ i in s.U, rwMtx s A q i * bkMtx s A r i = if q = r then 1 else 0 := by
  filter_upwards [room_ev s q.pos hA] with i hi
  exact row_back hi q r

lemma far (hA : 2*(m:ℝ) ≤ A) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (q : Fin m) {z : ℂ} (hz : ‖z‖ = 1) (hf : 1000/m < dist z (phase m q))
    (h : m * Real.exp (-b) ≤ 1/1000) :
    ((rise s A t z).seq (rwMtx s A q)).AtMost (spray A t b - 2) := by
  intro r hr
  have ev := (line s A).eventually_card_le_exp (show (0:ℝ) < 1 by norm_num)
  filter_upwards [room_ev s q.pos hA, mist s (by linarith : 0 ≤ A) ht hb (r+2) (by linarith),
    ev] with i hi he hc y x
  simp only [Fintype.card_fin] at hc
  rw [Mat.seq_apply, rise, rwMtx, mul_inject, one_mul]
  simp only [row, Matrix.of_apply]
  rw [reconstruct (rw_end hi q y)]
  refine (far_rw hi q y z hz hf h x.val).trans ?_
  grw [hc, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [he x])
end ReefDFT
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
