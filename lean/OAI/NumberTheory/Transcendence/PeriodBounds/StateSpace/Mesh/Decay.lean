module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region

/-!
# Exponentially small envelopes

We have many estimates with exponentially falling error (`Bond.fee`). Uniformity
critical. This file has convenience API for building envelopes: write down a
function of the radius *alone* (candidate upper bound), prove it decays via
combinators; then apply `Bond.Decays.major` and `Bond.wait` in tandem to pay for
it. See example at end.

Simple convenience layer for the particular uniform Bond/delay system
(`StateSpace.Region`). Compare e.g. Fast in `PeriodRelations.MW.AnalyticBall` for
exponential decay via cofinite convergence after weighting.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Bond

open Filter
open scoped Topology

/-- Exponentially decreasing (in norm). -/
def Decays (f : ℕ → ℝ) : Prop := ∃ a : Bond, ∀ n, ‖f n‖ ≤ a.fee n

variable {f g : ℕ → ℝ}

lemma Decays.major (h : Decays f) : ∀ᶠ b : Bond in atTop, ∀ n, f n ≤ b.fee n := by
  obtain ⟨a, ha⟩ := h
  filter_upwards [eventually_ge_atTop a] with b hb n
  exact le_trans (le_abs_self _) ((ha n).trans (hb.2 n))

lemma Decays.mono (hg : Decays g) (h : ∀ n, ‖f n‖ ≤ g n) : Decays f :=
  let ⟨a,ha⟩ := hg
  ⟨a, fun n => (h n).trans (le_trans (le_abs_self _) (ha n))⟩

lemma Decays.congr (hf : Decays f) (h : ∀ n, f n = g n) : Decays g :=
  funext h ▸ hf

lemma decay_fee (a : Bond) : Decays a.fee :=
  ⟨a, fun n => (abs_of_nonneg (a.fee_nonneg n)).le⟩

lemma Decays.exp {r : ℝ} (hr : 0 < r) : Decays fun n => Real.exp (-r * n) :=
  ⟨⟨0,1,r,zero_le_one,hr⟩, fun n => by simp [fee]⟩

/-- Inverse powers of a radix (> 1). -/
lemma Decays.radix {b : ℝ} (hb : 1 < b) : Decays fun n => (b ^ n)⁻¹ :=
  (Decays.exp (Real.log_pos hb)).congr fun n => by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log]
    exact lt_trans zero_lt_one hb

lemma Decays.add (hf : Decays f) (hg : Decays g) : Decays fun n => f n + g n :=
  let ⟨a, ha⟩ := hf
  let ⟨b, hb⟩ := hg
  ⟨a+b, fun n =>
    (norm_add_le ..).trans ((add_le_add (ha n) (hb n)).trans (fee_add ..))⟩

lemma Decays.abs (h : Decays f) : Decays fun n => |f n| :=
  let ⟨a, ha⟩ := h
  ⟨a, fun n => le_trans (abs_abs _).le (ha n)⟩

lemma Decays.sqrt (h : Decays f) : Decays fun n => √(f n) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨⟨0, √a.amp, a.rate / 2, Real.sqrt_nonneg _, half_pos a.rate_pos⟩, fun n => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), fee]
  dsimp
  refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans (le_abs_self _) ((ha n).trans ?_)⟩
  rw [mul_pow, Real.sq_sqrt a.amp_nn, pow_two, ← Real.exp_add, fee]
  rw [show _ + _ = -a.rate * n from ?_]
  ring

lemma Decays.const_mul (h : Decays f) (C : ℝ) : Decays fun n => C * f n := by
  obtain ⟨a, ha⟩ := h
  refine ⟨⟨0, ‖C‖ * a.amp, a.rate, mul_nonneg (norm_nonneg _) a.amp_nn, a.rate_pos⟩, fun n => ?_⟩
  rw [norm_mul, fee]
  dsimp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha n) (abs_nonneg _)

lemma Decays.mul_const (h : Decays f) (C : ℝ) : Decays fun n => f n * C :=
  (h.const_mul C).congr fun _ => mul_comm ..

lemma Decays.zero : Decays fun _ => 0 :=
  ⟨default, fun n => by rw [norm_zero]; exact fee_nonneg _ _⟩

lemma fee_le (a : Bond) (n : ℕ) : a.fee n ≤ a.amp :=
  (a.fee_anti (Nat.zero_le n)).trans (by simp [fee])

lemma Decays.mul (hf : Decays f) (hg : Decays g) : Decays fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  refine (hg.abs.const_mul a.amp).mono fun n => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((ha n).trans (a.fee_le n)) (norm_nonneg _)

lemma Decays.linear_mul (hf : Decays f) : Decays fun n => n * f n := by
  obtain ⟨a, ha⟩ := hf
  let r := a.rate / 2
  have hr : 0 < r := half_pos a.rate_pos
  refine ((Decays.exp hr).const_mul (r⁻¹ * a.amp)).mono fun n => ?_
  rw [norm_mul, Real.norm_eq_abs (n:ℝ), abs_of_nonneg (Nat.cast_nonneg n)]
  have h : (n:ℝ) ≤ r⁻¹ * Real.exp (r * n) :=
    (le_inv_mul_iff₀ hr).mpr
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  calc
    _ ≤ (r⁻¹ * Real.exp (r * n)) * a.fee n :=
      mul_le_mul h (ha n) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [fee, mul_mul_mul_comm, ← Real.exp_add]
      rw [show r * n + -a.rate * n = -r * n by dsimp [r]; ring]

lemma Decays.poly_mul (hf : Decays f) (k : ℕ) : Decays fun n => (n:ℝ)^k * f n := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa only [pow_succ', mul_assoc] using ih.linear_mul

/-- Speed up or slow down (linearly). -/
lemma Decays.along (hf : Decays f) {k : ℝ} (hk : 0 < k) (C : ℝ)
    {i : ℕ → ℕ} (hi : ∀ n, k * n ≤ i n + C) :
    Decays fun n => f (i n) := by
  obtain ⟨a, ha⟩ := hf
  refine ((Decays.exp (mul_pos a.rate_pos hk)).const_mul
    (a.amp * Real.exp (a.rate * C))).mono fun n => le_trans (ha (i n)) ?_
  rw [fee, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) a.amp_nn
  linarith only [mul_le_mul_of_nonneg_left (hi n) a.rate_pos.le]

private lemma div_le (n : ℕ) {k : ℕ} (hk : 0 < k) :
    (n:ℝ) ≤ k * (((n/k : ℕ):ℝ)+1) := by
  exact_mod_cast (Nat.lt_mul_div_succ n hk).le

lemma Decays.div (hf : Decays f) (k : ℕ) (hk : 0 < k) :
    Decays fun n => f (n/k) := by
  have H : 0 < (k:ℝ) := by exact_mod_cast hk
  exact hf.along (inv_pos.mpr H) 1 fun n => (inv_mul_le_iff₀ H).mpr (div_le _ hk)

lemma Decays.half (hf : Decays f) : Decays fun n => f (n/2) :=
  hf.div 2 (by decide)

lemma Decays.back (hf : Decays f) (d : ℕ) : Decays fun n => f (n - d) :=
  hf.along zero_lt_one d fun n => by
    rw [one_mul]
    exact_mod_cast show n ≤ n - d + d by omega

/-! ## Delay control -/

/-- Can force any lower bound on delay. -/
lemma long (d : ℕ) : ∀ᶠ b : Bond in atTop, d ≤ b.delay :=
  (eventually_ge_atTop ({ (default : Bond) with delay := d } : Bond)).mono fun _ h => h.1

lemma later_than (a : Bond) :
    ∀ᶠ b : Bond in atTop, ∀ {S n}, b.Ready S n → a.Ready S n :=
  (long a.delay).mono fun _ h _ _ g => g.faster h

lemma ample (C : ℝ) :
    ∀ᶠ b : Bond in atTop, ∀ {S n}, b.Ready S n → C * max 1 S ≤ n := by
  obtain ⟨d,hd⟩ := exists_nat_gt C
  filter_upwards [long d] with b hb S n h
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_trans hd.le (Nat.cast_le.mpr hb)) (by positivity)) h

/-- Delay transfer, allowing linear radius shrink with losses proportional
to original scale; also changing scale. -/
lemma defer (a : Bond) (C K : ℝ) :
    ∀ᶠ b : Bond in atTop, ∀ {S n}, b.Ready S n →
      ∀ {S' : ℝ} {m : ℕ}, S' ≤ K * max 1 S →
      (n:ℝ) ≤ C * (m + max 1 S) → a.Ready S' m := by
  let c := max 1 C
  have cp : 0 < c := by unfold c; positivity
  filter_upwards [ample (c * (a.delay * max 1 K + 1))] with b hb S n hn S' m hs h
  have e : max 1 S' ≤ max 1 K * max 1 S := max_le
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
    (hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  unfold Ready
  apply le_trans (mul_le_mul_of_nonneg_left e (by positivity))
  have e₂ : (n:ℝ) ≤ c * (m + max 1 S) :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have e₃ := (hb hn).trans e₂
  rw [mul_assoc] at e₃
  linarith only [le_of_mul_le_mul_left e₃ cp]

lemma wait (a : Bond) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ b : Bond in atTop, ∀ {S n}, b.Ready S n → a.Ready S (n/k) := by
  filter_upwards [defer a k 1] with b hb S n hn
  apply hb hn (by simp)
  exact le_trans (div_le n hk) (by gcongr; exact le_max_left ..)

/-!
## Example

Uniform error handling with mixed scales. Note the quantifier order:
`a b` come before any further parameters `x y z`; `c` still must too.
Typical Lipschitz constants, error envelopes, etc. will depend on the
ambient dimension (or compactness bound, etc.); put those parameters
first as well.
-/

example (a b : Bond) (L : ℝ) (hL : 0 ≤ L) :
    ∃ c : Bond, ∀ (S : ℝ) (x y z : ℕ → ℝ),
      (∀ n, a.Ready (2*S+1) n → x n ≤ a.fee n) →
      (∀ n, b.Ready S n → y n ≤ b.fee n) →
      (∀ n, z n ≤ √(L * x n) + n * y (n/2)) →
      ∀ n, c.Ready S n → z n ≤ c.fee n := by
  apply Eventually.exists (f:=atTop)
  have bound := (a.decay_fee.const_mul L).sqrt.add b.decay_fee.half.linear_mul
  filter_upwards [bound.major, a.defer 1 3, b.wait 2 (by decide)] with
    c hc dx dy S x y z hx hy hz n hn
  refine le_trans (hz n) (le_trans ?_ (hc n))
  gcongr
  · apply hx
    apply dx hn <;> linarith only [le_max_left 1 S, le_max_right 1 S]
  · exact hy _ (dy hn)

end OAI.NumberTheory.Transcendence.PeriodBounds.Bond
