module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Window widths for pairing

Apply the analytic nil-window test with two sampled radii, relative
log-gap `S/5`; points are stable well inside log-radius `C*K`.

The width of a window is narrow on the inner scale for damping.
But many windows cover the available mode bandwidth with gain, since
`K/S` is smaller than slack `h` by a power factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Filter Presentation Calibration
open scoped Topology Matrix.Norms.L2Operator

variable {p : Plan}

namespace Width

def blocks (p : Plan) (n : ℕ) : ℕ := ⌈p.h n ^ 2⌉₊

instance (n) : NeZero (blocks p n) := ⟨(Nat.ceil_pos.mpr (pow_pos (p.h_pos n) _)).ne'⟩

lemma blocks_large : ∀ᶠ n in p.U, 4 ≤ blocks p n := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop 2)] with n hn
  have : (4:ℝ) ≤ (blocks p n : ℝ) := le_trans (by nlinarith) (Nat.le_ceil (p.h n ^ 2))
  exact_mod_cast this

lemma blocks_le (n : ℕ) : (blocks p n : ℝ) ≤ 2 * p.h n ^ 3 := by
  refine (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_
  have h := (p.one_lt_h n).le
  linarith [one_le_pow₀ (n:=2) h, pow_le_pow_right₀ h (by decide : 2 ≤ 3)]

variable (w : Waist p)

def rate (n : ℕ) : ℝ := (w.S n * p.h n)⁻¹

def span (n b : ℕ) : ℕ := ⌈rate w n / p.t n b⌉₊

lemma rate_pos (n : ℕ) : 0 < rate w n :=
  inv_pos.mpr (mul_pos (w.S_pos n) (p.h_pos n))

instance (n b : ℕ) : NeZero (span w n b) :=
  ⟨(Nat.ceil_pos.mpr (div_pos (rate_pos w n) (p.t_pos n b))).ne'⟩

lemma le_span (n b : ℕ) :
    rate w n ≤ p.t n b * span w n b :=
  (div_le_iff₀' (p.t_pos ..)).mp (Nat.le_ceil _)

lemma span_limit (n : ℕ) :
    Tendsto (fun b => p.t n b * span w n b) cloud (𝓝 (rate w n)) := by
  have up : Tendsto (fun b => rate w n + p.t n b) cloud (𝓝 (rate w n)) := by
    simpa using (tendsto_const_nhds (x := rate w n)).add (p.t_small n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (le_span w n) (fun b => ?_)
  calc
    _ ≤ _ * (_ + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (div_pos (rate_pos w n) (p.t_pos n b)).le).le (p.t_pos ..).le
    _ = rate w n + p.t n b := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (p.t_pos ..).ne']

lemma span_fits : p.Fits (fun n b => span w n b) := by
  refine ⟨1, .of_forall fun n => ?_⟩
  have lim : Tendsto (fun b => p.t n b ^ 2 * p.K n ^ 2 * (span w n b : ℝ)) cloud (𝓝 0) := by
    have h := ((p.t_small n).mul_const (p.K n ^ 2)).mul (span_limit w n)
    rw [zero_mul, zero_mul] at h
    exact h.congr (fun _ => by ring)
  refine (lim.eventually (ge_mem_nhds zero_lt_one)).mono fun b hb => le_trans ?_ hb
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rate_tiny :
    Tendsto (fun n => rate w n * p.K n) p.U (𝓝 0) := by
  have slack : 0 < w.β + p.a - 1 := by linarith [w.lower]
  have lim : Tendsto (fun n => p.K n ^ (w.β + p.a - 1)) p.U atTop :=
    (tendsto_rpow_atTop slack).comp p.K_grows
  refine lim.inv_tendsto_atTop.congr fun n => ?_
  simp only [Real.rpow_sub (p.K_pos _), Real.rpow_add (p.K_pos _), Real.rpow_one,
    Pi.inv_apply, inv_div, rate, Waist.S, Plan.h]
  rw [div_eq_mul_inv, mul_comm]

lemma narrow {δ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      p.t n b * span w n b * (c * p.K n) ≤ δ := by
  have ht := (rate_tiny w).mul_const c
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  rw [mul_right_comm, mul_assoc] at hn
  exact ((span_limit w n).mul_const _).eventually (ge_mem_nhds hn)

abbrev total (n b : ℕ) : ℕ := blocks p n * span w n b

lemma gain (n b : ℕ) :
    p.h n ≤ p.t n b * total w n b * w.S n := by
  calc
    p.h n = p.h n ^ 2 * rate w n * w.S n := by
      rw [rate]; field_simp [(w.S_pos n).ne', (p.h_pos n).ne']
    _ ≤ blocks p n * (p.t n b * span w n b) * w.S n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.le_ceil _) (le_span w n b) (rate_pos w n).le (Nat.cast_nonneg _))
        (w.S_pos n).le
    _ = _ := by rw [total, Nat.cast_mul, mul_left_comm]

lemma long_enough (c : ℝ) :
    ∀ᶠ n in p.U, ∀ b,
      c ≤ p.t n b * total w n b * (w.S n / 5) := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (c*5))] with n hn b
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by norm_num)).mpr (hn.trans (gain w n b))

lemma lanes_small {R α} (hR : 0 ≤ R) (ha : 0 < α) :
    ∀ᶠ n in p.U, ∀ b,
      (lanes w R n b : ℝ) ≤ α * total w n b := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (R / α))] with n hn b
  apply (mul_le_mul_iff_right₀ (mul_pos (p.t_pos n b) (w.S_pos n))).mp
  refine (lanes_le w hR n b).trans ?_
  nlinarith only [(div_le_iff₀ ha).mp (hn.trans (gain w n b))]

end Width

/-! ## Width and analytic bounds on program gates -/

variable {w : Waist p} {f : SelectedScales p} {X : Rack}

abbrev via (f : SelectedScales p) (X : Rack) (g : Program X) (i : f.I) (s : p.P) (b : ℕ) :
    PolyGate (X (f.n i) b) :=
  PolyGate.conj (f.σ i s b) (g (f.n i) b)

/-- Bounds on a polynomial gate on the closed disk. -/
structure Bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℝ) (g : PolyGate ι) : Prop where
  degree : ∀ i j, ((g.val i j).natDegree : ℝ) ≤ d
  norm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(eval z g).val‖ ≤ Real.exp (1 / t)

def Scene (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (α : ℝ) (i : f.I) (s : p.P) : Prop :=
  ∀ᶠ b in cloud,
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) ∧
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b)⁻¹

private lemma Usable.bound {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud,
      Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) := by
  obtain ⟨R, hR, hpay⟩ := ((eventually_ge_atTop 0).and hg.fare).exists
  have he := hf.choose
    (fun n b v c => MatrixHeight.LocalPolyBound v (lanes w R n b) c (g n b).val)
    (tariff_cheap p R) (hpay.mono fun _ hn => hn.mono fun _ hb => hb.1)
  filter_upwards [he, f.eventually (Width.lanes_small w hR ha)] with i hi hl s
  filter_upwards [hi s] with b hb
  obtain ⟨x, _, hc, hx⟩ := hb
  constructor
  · intro j k
    exact le_trans (Nat.cast_le.mpr
      ((PolyGate.natDegree_conj_le ..).trans (hx.degree j k))) (hl b)
  · intro z hz
    rw [via, PolyGate.eval_conj]
    apply (hx.arch z hz).trans
    rw [Real.exp_le_exp, le_div_iff₀' (p.t_pos ..)]
    exact hc.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (p.one_lt_h _).le) |>.trans_eq (by norm_num))

lemma Usable.scene {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, Scene f w X g α i s := by
  filter_upwards [hg.bound hf ha, hg.inv.bound hf ha] with i hi hj s
  exact (hi s).and (hj s)

abbrev evalAt (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (i : f.I) (s : p.P) (θ : Phases) (b : ℕ) :=
  eval (Phase.z (w.S (f.n i)) (θ b)) (via f X g i s b)

def Matches (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X) (d : Act f X X)
    (i : f.I) (s : p.P) : Prop :=
  ∀ θ, ∀ᶠ b in cloud, (d i s θ).mat b = (evalAt f w X g i s θ b).val

lemma Binds.agreement {g : Program X} {d : Act f X X} (h : Binds f w X g d) :
    ∀ᶠ i in f.V, ∀ s, Matches f w X g d i s :=
  h.2.mono fun _ hi s θ => (hi s θ).mono fun _ hb => hb.trans (PolyGate.eval_conj ..).symm

lemma Drives.norm {d : Act f X X} (h : Drives f w X d) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ, ∀ᶠ b in cloud,
      ‖(d i s θ).mat b‖ ≤ Real.exp (1 / p.t (f.n i) b) ∧
      ‖(d i s θ).back b‖ ≤ Real.exp (1 / p.t (f.n i) b) := by
  obtain ⟨g, hg⟩ := h
  filter_upwards [hg.agreement, hg.1.scene hf zero_lt_one] with i hi hj s θ
  filter_upwards [hi s θ, hj s] with b hb hc
  have he : (d i s θ).back b = (evalAt f w X g i s θ b)⁻¹.val :=
    left_inv_eq_right_inv ((d i s θ).backward b) (by rw [hb]; exact Units.mul_inv _)
  rw [he, hb]
  have hz := Phase.norm_z_le_one (w.S_pos (f.n i)).le (θ b)
  exact ⟨hc.1.norm _ hz, hc.2.norm _ hz⟩
