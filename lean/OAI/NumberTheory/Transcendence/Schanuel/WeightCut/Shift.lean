module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Weights

/-!
# Weight shift sizes

Our finite windows on the full bus slide by a fixed number of bits per unit weight.
This amounts to a power-of-two choice of the growth unit in a MovingFlags dial.

Scalar bookkeeping here, for both cube interpolation (Cylinder) and finale profiles
(MovingFlags).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.WeightCut

open MovingFlags Filter Topology

/-- A weight increment slides the origin by this many bits. The slightly
larger tick size supplies enough resolution for cylinder interpolation.
Asymptotically one tick count times log(2)/log(k) tends to 1. -/
def tick (k : ℝ) : ℕ := ⌈(Real.log k + Real.log (Real.log k)) / Real.log 2⌉₊

def radius (R : ℕ) (k : ℝ) : ℕ := tick k * R

/-- Width in bits of the finite band. -/
def band (R : ℕ) (k : ℝ) : ℕ := radius R k + radius R k

lemma radius_add (R w : ℕ) (k : ℝ) :
    radius (R + w) k = radius R k + radius w k := mul_add ..

lemma radius_mono {R R' : ℕ} (h : R ≤ R') (k : ℝ) :
    radius R k ≤ radius R' k := Nat.mul_le_mul_left _ h

private lemma L : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma tick_tendsto :
    Tendsto (fun k => tick k * Real.log 2 / Real.log k) atTop (𝓝 1) := by
  let f (k : ℝ) := Real.log k + Real.log (Real.log k)
  have hf : Tendsto f atTop atTop :=
    Real.tendsto_log_atTop.atTop_add_atTop
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have ht : Tendsto (fun k => tick k / (f k / Real.log 2)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp (hf.atTop_div_const L)
  have hu : Tendsto (fun k => f k / Real.log k) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (show Tendsto (fun k =>
      1 + Real.log (Real.log k) / Real.log k) _ (𝓝 1) from ?_)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
      rw [show f k = Real.log k + Real.log (Real.log k) from rfl,
        add_div, div_self (Real.log_pos hk).ne']
    · simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.add
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop)
  have := ht.mul hu
  rw [one_mul] at this
  apply this.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_div_eq_mul_div, ← mul_div_assoc, div_mul_cancel₀ _ hk.ne']

lemma radius_tendsto (R : ℕ) :
    Tendsto (fun k => radius R k * Real.log 2 / Real.log k) atTop (𝓝 (R : ℝ)) := by
  have := tick_tendsto.const_mul (R : ℝ)
  rw [mul_one] at this
  apply this.congr
  intro k
  rw [radius, Nat.cast_mul, ← mul_div_assoc, ← mul_assoc, mul_comm (R : ℝ)]

lemma band_tendsto (R : ℕ) :
    Tendsto (fun k => band R k * Real.log 2 / Real.log k) atTop
      (𝓝 (2 * (R : ℝ))) := by
  simp only [band, ← radius_add]
  simpa only [Nat.cast_add, two_mul] using radius_tendsto (R + R)

lemma power_lower (c : ℝ) : ∀ᶠ k in atTop, c * k ≤ (2 : ℝ) ^ tick k := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop c)] with k hk hk'
  have hk₀ : 0 < k := one_pos.trans hk
  refine (mul_le_mul_of_nonneg_right hk' hk₀.le).trans ?_
  rw [mul_comm, ← Real.log_le_log_iff (mul_pos hk₀ (Real.log_pos hk)) (by positivity),
    Real.log_mul hk₀.ne' (Real.log_pos hk).ne', Real.log_pow, ← div_le_iff₀ L]
  exact Nat.le_ceil _

lemma power_tendsto : Tendsto (fun k => (2 : ℝ) ^ tick k) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [power_lower 1] with k hk
  simpa using hk

variable {ι : Type*} {u : Ultrafilter ι}

/-- Power-of-two scale. -/
def dial (K : LogScale u) : WeightScale K where
  base := unitGerm u (fun i => Units.mk0 ((2 : ℂ) ^ tick (K.height i)) (by simp))
  sub_ratio := by
    rw [Units.val_div_eq_div_val]
    refine (K.log.sub_seqGerm (fun i =>
      (2 : ℂ) ^ tick (K.height i) / (K.height i : ℂ))).mpr ?_
    intro c hc
    filter_upwards [K.grows.eventually (eventually_gt_atTop (1 : ℝ)),
      (tick_tendsto.comp K.grows).eventually
        (ge_mem_nhds (lt_add_of_pos_left (1 : ℝ) hc))] with i hi he
    have h : 0 < K.height i := one_pos.trans hi
    rw [norm_div, Complex.norm_real, norm_pow, Complex.norm_ofNat,
      Real.norm_of_nonneg h.le, div_le_iff₀ h,
      ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' h.ne', Real.log_pow, Real.log_exp]
    simpa only [LogScale.log, add_mul, one_mul] using (div_le_iff₀ (Real.log_pos hi)).mp he
  sub_ratio' := by
    rw [Units.val_div_eq_div_val]
    refine K.log.sub_of_bounded
      (x := fun i => (K.height i : ℂ) / (2 : ℂ) ^ tick (K.height i)) 1 ?_
    filter_upwards [K.grows.eventually (eventually_gt_atTop (0 : ℝ)),
      K.grows.eventually (power_lower 1)] with i hi he
    simpa [abs_of_pos hi, div_le_iff₀] using he

lemma dial_val (K : LogScale u) :
    (dial K).base.val = seqGerm u (fun i => (2 : ℂ) ^ tick (K.height i)) := rfl

lemma dial_pow (K : LogScale u) (w : ℕ) :
    (dial K).base.val ^ w = seqGerm u (fun i => (2 : ℂ) ^ radius w (K.height i)) := by
  simp only [dial_val, radius, pow_mul]
  rfl

/-- Bit offset for a band of width `band R k`. -/
def start (R w : ℕ) (k : ℝ) (N : ℕ) : ℕ :=
  N - radius R k + radius w k

section
variable {R w N : ℕ} {k : ℝ}

lemma start_end (h : band R k ≤ N) :
    start R w k N + band R k = N + radius (R + w) k := by
  rw [start, radius_add]
  unfold band at *
  omega

lemma start_le (hw : w ≤ R) (h : band R k ≤ N) :
    start R w k N ≤ N := by
  have := radius_mono hw k
  unfold start
  unfold band at h
  omega

lemma end_le (hw : w ≤ R) (h : band R k ≤ N) :
    start R w k N + band R k ≤ N + N :=
  Nat.add_le_add (start_le hw h) h

end

lemma radius_lower (c : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ k in atTop, ⌈c * Real.log k⌉₊ ≤ radius R k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (c * Real.log 2))] with R hR
  filter_upwards [(radius_tendsto R).eventually (le_mem_nhds hR),
    eventually_gt_atTop (1 : ℝ)] with k hk hk'
  rw [Nat.ceil_le]
  apply le_of_mul_le_mul_right _ L
  rw [mul_right_comm]
  exact (le_div_iff₀ (Real.log_pos hk')).mp hk

lemma band_upper (R : ℕ) : ∀ᶠ k in atTop, (band R k : ℝ) ≤ k := by
  have h := (band_tendsto R).mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds L), eventually_gt_atTop (1 : ℝ)] with k hk hk'
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos hk').ne',
    div_le_iff₀ (show 0 < id k from one_pos.trans hk'), mul_comm (Real.log 2)] at hk
  exact le_of_mul_le_mul_right hk L

lemma start_ratio (R v w : ℕ) (K : LogScale u) (N : ι → ℕ) :
    seqGerm u (fun i =>
      (2 : ℂ) ^ start R v (K.height i) (N i) / (2 : ℂ) ^ start R w (K.height i) (N i)) =
        (dial K).base.val ^ v / (dial K).base.val ^ w := by
  simp only [start, dial_pow, pow_add,
    mul_div_mul_left _ _ (pow_ne_zero _ (two_ne_zero' ℂ))]
  rfl

/-- Matrix entries are rescaled by powers of two determined by bit offsets. -/
lemma turn_entry (R : ℕ) (K : LogScale u) (N : ι → ℕ)
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (w : I → ℕ) (v : J → ℕ) (M : Matrix J I (UltraGerm u ℂ)) (j i) :
    (dial K).turn w v M j i =
      M j i * seqGerm u (fun t =>
        (2 : ℂ) ^ start R (w i) (K.height t) (N t) /
          (2 : ℂ) ^ start R (v j) (K.height t) (N t)) := by
  rw [WeightScale.turn_apply, start_ratio, Units.val_inv_eq_inv_val, inv_pow, div_eq_mul_inv]
  ac_rfl

end OAI.NumberTheory.Transcendence.Schanuel.WeightCut
