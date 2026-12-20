module

public import OAI.NumberTheory.RankCircuits.Aero.Dart

/-! # Held sensor cost -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S) (σ : Arch K) (M : Mesh) {z : Sensor K α}


variable {B : ℝ}

lemma ratio_le (hB : 1 ≤ B) : Real.exp (-B) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp B])

def delta (B : ℝ) := 2*Real.exp (-B)

lemma exp_delta (hB : 1 ≤ B) : Real.exp (-delta B) + Real.exp (-B) ≤ 1 := by
  rw [Real.exp_neg,← one_div,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have h := ratio_le hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  unfold delta
  nlinarith [Real.exp_pos (-B)]


def eased (b : Band) (s B : ℝ) :=
  (s*(b.a+b.b) - delta B) / (2*s)

lemma easing {b : Band} {s : ℝ} (hB : 1 ≤ B) (hs : 1 ≤ s*b.a) :
    0 < s ∧ 0 < eased b s B ∧
    2*s * (-Real.log (eased b s B) - Real.log (reach b)) ≤ 100 * Real.exp (-B) / b.a := by
  have ha := b.pos
  have sp := pos_of_mul_pos_left (zero_lt_one.trans_le hs) ha.le
  have hb : 1 ≤ s*b.b := hs.trans (mul_le_mul_of_nonneg_left b.lt.le sp.le)
  have hd : delta B ≤ 1 := by unfold delta; linarith [ratio_le hB]
  have p : s*b.a ≤ s*(b.a+b.b) - delta B := by linarith
  have q := (mul_pos sp ha).trans_le p
  have he : 0 < eased b s B := div_pos q (by positivity)
  refine ⟨sp,he,?_⟩
  rw [← Real.log_inv,← Real.log_div (inv_pos.mpr he).ne' (reach_pos b).ne']
  calc
    _ ≤ 2*s * ((eased b s B)⁻¹ / reach b - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr he) (reach_pos b))) (by positivity)
    _ = 2*s * delta B / (s*(b.a+b.b)-delta B) := by
      unfold eased reach; field_simp; ring
    _ ≤ 2*s * delta B / (s*b.a) := div_le_div_of_nonneg_left (by unfold delta; positivity)
      (mul_pos sp ha) p
    _ ≤ _ := by unfold delta; field_simp; linarith


def lamp (f : ℂ) (b : Band) (s B : ℝ) (j k : ℕ) :=
  cell (f * glow (-(s*b.a))) j k * glow (-delta B) ^ k

lemma lamp_bound {f : ℂ} {b : Band} {s : ℝ} (hB : 1 ≤ B)
    (hf : B + Real.log (max 1 ‖f‖) ≤ s*b.a) (j k : ℕ) :
    ‖lamp f b s B j k‖ ≤ 1 := by
  have h : ‖f * glow (-(s*b.a))‖ ≤ Real.exp (-B) := by
    rw [norm_mul,norm_glow,Real.exp_neg (s*b.a),← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← Real.exp_add]
    exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (by linarith))
  unfold lamp cell
  rw [norm_mul,norm_pow,norm_glow,norm_mul,norm_pow,Complex.norm_natCast]
  rcases le_or_gt k j with g|g
  swap; · simp [Nat.choose_eq_zero_of_lt g]
  rw [mul_comm, ← mul_assoc, mul_right_comm]
  refine le_trans ?_ (pow_le_one₀ (by positivity) ((add_le_add le_rfl h).trans (exp_delta hB)) (n:=j))
  rw [add_pow]
  exact Finset.single_le_sum (f:=fun k => Real.exp (-delta B)^k *
    ‖f * glow (-(s*b.a))‖ ^ (j-k) * (j.choose k : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le g))


lemma glow_pow (x) (n : ℕ) :
    glow x ^ n = glow (n*x) := by simp [glow, Real.exp_nat_mul]

lemma lamp_eq (f : ℂ) (b : Band) {s : ℝ} (hs : 0 < s) (B t : ℝ) (j k : ℕ) :
    weightCell f b s j k =
      lamp f b s B j k * tail (eased b s B) (2*s) 0 t k := by
  unfold weightCell lamp tail cell
  rcases le_or_gt k j with g|g
  swap; · simp [Nat.choose_eq_zero_of_lt g]
  rw [mul_pow, glow_pow, glow_pow]
  simp only [mul_assoc,glow_mul, Nat.cast_sub g, Pi.zero_apply]
  congr 3
  unfold eased
  field_simp; ring

variable [Finite α] [Nonempty α] {ε : ℝ}


lemma load_held (hB : 1 ≤ B)
    (hb : ∀ x, B + Real.log (max 1 ‖σ (z.read x)‖) ≤ z.size * z.band.a)
    {r : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∀ᶠ i in p.f,
      Pay (load i σ z r) (100 * Real.exp (-B) / z.band.a + ε)
        (stamp (mk i) (S.core z.plus) z.read) := by
  have hl : 1 ≤ z.size * z.band.a :=
    (hB.trans (le_add_of_nonneg_right (Real.log_nonneg (le_max_left ..)))).trans
      (hb (Classical.ofNonempty))
  obtain ⟨hs,he,le⟩ := easing hB hl
  filter_upwards [vent p _ (row_limit hr) z.read (half_pos hε),
      fare_limit p (mistOK_zero he (mul_pos zero_lt_two hs)) hr (half_pos hε) (space hs.le)]
    with i vent fare
  let A (x : α) (j k : Seat r i.t) := lamp (σ (z.read x)) z.band z.size B j.val k.val
  have kiosk := vent.beam (S.core z.plus) A
    (fun _ _ e => by unfold A; rw [e])
    (c:=0) (fun x _ _ => by rw [mul_zero,Real.exp_zero]; exact lamp_bound hB (hb x) ..)
  unfold load dart
  simp_rw [lamp_eq _ _ hs B i.t]
  refine ((Pay.trans (fare.send _ A) kiosk).adjust _).budget ?_
  have nn : 0 ≤ 100 * Real.exp (-B) / z.band.a := by have := z.band.pos; positivity
  rw [charge,rebate,shift_zero he]
  split
  · simp; linarith
  · unfold ideal span
    linear_combination le

lemma ticket_held [NumberField K] (m : Mean (Rep S)) (hn : 0 < n) {x : Config S K α}
    (hx : x.Valid) (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) (hB : 1 ≤ B)
    (hb : ∀ x, B + Real.log (max 1 ‖σ (z.read x)‖) ≤ z.size * z.band.a) :
    ticket m σ M n (x + sensor z) ≤
      ticket m σ M n x + 100 * Real.exp (-B) / z.band.a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_assoc]
  refine (play_quote m (.arch σ 1 zero_lt_one) M hn (hx.add (good_sensor.mpr hz))).le'
    ((play_quote m (.arch σ 1 zero_lt_one) M hn hx).add (quote_const ..)) fun p => ?_
  filter_upwards [eventually_all.mpr (fun o : Pick n =>
    load_held p σ hB hb (radius_nn M z o) hε)] with i g
  apply peak_le hn hx.sep.add
  rw [map_add,boxes_sensor]
  rintro _ ⟨u,hu,_,⟨o,rfl⟩,rfl⟩
  refine (cost_mono ((((g o).repeatBy n).sub (packet_load i σ M hz hn o)).use
    (box_hand hu h)).le).trans ?_
  rw [cost_coin,mul_add (n:ℝ) (play ..),EReal.coe_add]
  exact add_le_add (le_peak hn hx.sep hu) le_rfl
