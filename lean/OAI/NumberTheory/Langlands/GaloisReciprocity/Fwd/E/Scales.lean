module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
import OAI.Tactic.Langlands.Rapid.Gen.Rapid

/-! The price supersolution and scales.

Holds at internal cooling times through the full iteration. The logarithmic
allowance is for nonsummable residual price payments (even after crossing).
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

/-- Target price. -/
def goal (a : ℝ) := Real.exp (-2*a) / 2

/-- Translation per pulse at dial `a`. -/
def Seed.Δ (P : Seed) (a : ℝ) := goal a / P.d

lemma goal_pos (a : ℝ) : 0 < goal a := by unfold goal; positivity

lemma goal_le {a : ℝ} (h : 0 ≤ a) : goal a ≤ 1 := by
  have g := Real.exp_le_one_iff.mpr (by linarith : -2*a ≤ 0)
  unfold goal
  linarith

lemma Seed.Δ_pos (P : Seed) (a : ℝ) : 0 < P.Δ a :=
  div_pos (goal_pos a) P.pos

lemma Seed.Δ_le (P : Seed) {a : ℝ} (h : 0 ≤ a) : P.Δ a ≤ 1 :=
  (div_le_one P.pos).mpr ((goal_le h).trans P.one_le)

lemma Seed.Δ_eq (P : Seed) (a : ℝ) : P.d * P.Δ a = goal a := by
  unfold Seed.Δ
  field_simp [P.pos.ne']

private lemma decay (s d : ℝ) :
    goal (s+d) + Real.exp (-2*(s+d)) * d ≤ goal s := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*d)) (Real.exp_pos (-2*(s+d))).le
  rw [← Real.exp_add, show -2*(s+d)+2*d = -2*s by ring] at h
  unfold goal
  linarith only [h]

private lemma log_decay {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) :
    d / (1+(s+d)) ≤ Real.log (1+(s+d)) - Real.log (1+s) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+s)/(1+(s+d)))
  rw [Real.log_div (by positivity) (by positivity),
    div_sub_one (by positivity), show 1+s-(1+(s+d)) = -d by ring, neg_div] at h
  linarith only [h]

namespace Station

variable (e : Station P)

def H : ℝ := e.M ^ 120

def cap : ℕ := (e.m ^ 120) ^ 20

def β : ℝ := e.M ^ (-0.25 : ℝ)

/-- Accounting for mesh scale losses at the two ends. -/
def θ : ℝ := (1 + |P.η e.m|)^4

/-- Low trigger price budget at cooling time s. -/
def reserve (s : ℝ) : ℝ :=
  e.θ * goal s + e.β * (1 + Real.log (e.H ^ 22) - Real.log (1+s))

/-- Main price/weight. -/
def chunk (a s : ℝ) : ℝ :=
  e.θ * (Real.exp (-2*s) * goal a)

/-- Residual price. -/
def tailFee (s : ℝ) : ℝ :=
  e.β ^ 2 / (1+s)

lemma cap_eq : (e.cap : ℝ) = e.H ^ 20 := by simp [H, cap, Scale.M]

lemma θ_nn : 0 ≤ e.θ := by unfold θ; positivity

lemma chunk_nn (a s) : 0 ≤ e.chunk a s :=
  mul_nonneg e.θ_nn (mul_nonneg (Real.exp_pos _).le (goal_pos a).le)

lemma tailFee_nn {s} (hs : 0 ≤ s) : 0 ≤ e.tailFee s := by unfold tailFee; positivity

namespace Healthy

variable {e} (h : e.Healthy)
include h

lemma M_le : e.M ≤ e.H := by simpa [H] using h.large.pow_mono (by decide : 1 ≤ 120)

lemma dim_le : (P.d : ℝ) ≤ e.H := h.dim.trans h.M_le

lemma hundred : 100 ≤ e.H :=
  (le_trans (by norm_num) h.large.million).trans h.M_le

lemma one : 1 ≤ e.H := h.large.one.trans h.M_le

lemma pos : 0 < e.H := zero_lt_one.trans_le h.one

lemma xm : e.M ^ 101 ≤ e.H := h.large.pow_mono (by decide)

lemma gas_le (j) (t) : dist (e.showGas (e.scalar j t)) 0 ≤ e.H :=
  (h.gas_scalar j t).trans h.xm

lemma mono {a b : ℕ} (hab : a ≤ b) : e.H ^ a ≤ e.H ^ b :=
  pow_le_pow_right₀ h.one hab

lemma unit (a : ℕ) : 1 ≤ e.H ^ a := one_le_pow₀ h.one

lemma gain (a b : ℕ) (hab : a < b := by decide) : 100 * e.H ^ a ≤ e.H ^ b := by
  refine (mul_le_mul_of_nonneg_right h.hundred (pow_nonneg h.pos.le _)).trans ?_
  rw [← pow_succ']
  exact h.mono hab

lemma β_pos : 0 < e.β := Real.rpow_pos_of_pos h.large.pos _

lemma β_le : e.β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h.large.one (by norm_num)

lemma le_β : 1/e.H ≤ e.β := by
  apply le_trans (one_div_le_one_div_of_le h.large.pos h.M_le)
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h.large.one (by norm_num)

lemma β_eq : (e.k : ℝ) ^ (-0.005 : ℝ) = e.β ^ 2 := by
  rw [β, k_rpow, ← Real.rpow_mul_natCast h.large.pos.le]
  norm_num

lemma θ_le : e.θ ≤ 2 :=
  (pow_le_pow_left₀ (by positivity) (add_le_add_right h.eta 1) 4).trans (by norm_num)

lemma chunk_le {a s} (ha : 0 ≤ a) (hs : 0 ≤ s) : e.chunk a s ≤ 2 := by
  have u := Real.exp_le_one_iff.mpr (by linarith : -2*s ≤ 0)
  have v := goal_pos a
  calc e.chunk a s
    _ ≤ 2 * (1 * 1) := by
      unfold chunk
      gcongr
      · exact h.θ_le
      · exact goal_le ha
    _ = _ := by norm_num

lemma tailFee_le {s} (hs : 0 ≤ s) : e.tailFee s ≤ 1 :=
  (div_le_one (by positivity)).mpr
    ((pow_le_one₀ h.β_pos.le h.β_le).trans (by linarith))

lemma extra : 1 + e.H ^ 21 ≤ e.H ^ 22 := by
  linarith only [h.unit 21, h.gain 21 22]

lemma reserve_ge {s} (hs : 0 ≤ s) (hs' : s ≤ e.H ^ 21) :
    1/e.H ≤ e.reserve s := by
  have hx := Real.log_le_log (by positivity : 0 < 1+s)
    ((add_le_add_right hs' 1).trans h.extra)
  calc 1/e.H
    _ ≤ 0 + e.β * 1 := by simpa using h.le_β
    _ ≤ _ := add_le_add (mul_nonneg e.θ_nn (goal_pos s).le)
      (mul_le_mul_of_nonneg_left (by linarith only [hx]) h.β_pos.le)

lemma tailFee_ge {s} (hs : 0 ≤ s) (hs' : s ≤ e.H ^ 21) : 1 / e.H ^ 24 ≤ e.tailFee s := by
  have := h.pos
  calc 1 / e.H ^ 24
    _ = (1/e.H)^2 / e.H ^ 22 := by ring
    _ ≤ _ := by
      unfold tailFee
      apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h.le_β _)
        (by positivity) ((add_le_add_right hs' 1).trans h.extra)

theorem reserve_step {s a} (hs : 0 ≤ s) (hs' : s + P.Δ a ≤ e.H ^ 21)
    (hΔ : 2 * e.β ≤ P.Δ a) :
    e.reserve (s + P.Δ a) + e.tailFee (s + P.Δ a) + e.chunk a (s + P.Δ a) * (P.d : ℝ)⁻¹
      + 1/e.H ^ 24 ≤ e.reserve s := by
  have he := P.Δ_pos a
  have g := mul_le_mul_of_nonneg_left (decay s (P.Δ a)) e.θ_nn
  have eq : e.chunk a (s + P.Δ a) * (P.d : ℝ)⁻¹
      = e.θ * (Real.exp (-2*(s + P.Δ a)) * P.Δ a) := by
    unfold chunk Seed.Δ
    ring
  have l := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hΔ (by positivity)).trans (log_decay hs he.le)) h.β_pos.le
  rw [← mul_div_assoc, mul_left_comm _ 2, ← pow_two, mul_div_assoc] at l
  have t := h.tailFee_ge (by positivity) hs'
  rw [eq]
  unfold reserve
  unfold tailFee at t ⊢
  linarith only [g,l,t]

end Healthy
end Station

namespace Farm

variable (f : Farm P U)

lemma lim_H : Tendsto (fun i => (f i).H) U.f atTop :=
  (tendsto_pow_atTop (by decide : 120 ≠ 0)).comp f.lim_M

lemma lim_β : Tendsto (fun i => (f i).β) U.f (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.25)).comp f.lim_M

lemma lim_θ : Tendsto (fun i => (f i).θ) U.f (𝓝 1) := by
  simpa [Station.θ] using ((tendsto_const_nhds (x := 1)).add f.lim_eta.abs).pow 4

lemma lim_log_H : Tendsto (fun i => (f i).β * Real.log ((f i).H ^ 22)) U.f (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t ^ (-0.25 : ℝ) * Real.log ((t ^ 120) ^ 22))
      atTop (𝓝 0) := by
    simp only [Real.log_pow]
    eventual_growth
  exact h.comp f.lim_M

lemma lim_reserve (s) :
    Tendsto (fun i => (f i).reserve s) U.f (𝓝 (goal s)) := by
  have r := (f.lim_θ.mul_const (goal s)).add
    ((f.lim_β.add f.lim_log_H).sub (f.lim_β.mul_const (Real.log (1+s))))
  simpa only [Station.reserve, mul_sub, mul_add, mul_one, one_mul, zero_mul,
    add_zero, sub_zero] using r

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
