module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Tail
public import OAI.NumberTheory.ShaFiniteness.Thermal.Response.Radial

/-!
## Tangent regret

This is the first-order excess of a thermal test at scaled threshold z
over the classical switch risk. We allow a root multiplier a (one in
the asymptotic argument; also two, for comparing adjacent scales).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Input
variable (D)

/-- Classical switch score; at a=1 the same chord as `mix`. -/
def switch (a : ℝ) (w : D.Ω) := ρ p * D.X w + a * θ p * D.R w

lemma switch_bound (w) : D.switch 1 w ∈ Set.Icc (-M p) (M p) := by
  rw [switch, one_mul]
  have := ρ_pos p
  have := θ_pos p
  constructor
  · linear_combination ρ p * (D.X_bound w).1 + θ p * (D.R_bound w).1 +
      M p * ρ_add_θ p
  · linear_combination ρ p * (D.X_bound w).2 + θ p * (D.R_bound w).2 +
      M p * ρ_add_θ p

end Input

namespace Frame
variable (r : Frame D)

/-- In-limit joint law on endpoint/root slots. -/
def E := Read.mixture (fun i => D.law (some i)) (fun i => r.ν_nn (some i) ⊤)

lemma E_run (f) : r.E f = 𝔼 i, r.ν (some i) ⊤ * D.law (some i) f :=
  Read.mixture_run ..

lemma E_const (c) : r.E (fun _ => c) = c := by
  simp only [E_run, D.law_const, ← Finset.expect_mul, ν_avg, ν_total, one_mul]

lemma E_X : r.E D.X = 0 := by simp [E_run, D.X_mean]
lemma E_R : r.E D.R = 0 := by simp [E_run, D.R_mean]

lemma E_switch (a) : r.E (D.switch a) = 0 := by
  unfold Input.switch
  rw [Read.add, Read.mul, Read.mul, E_X, E_R]
  ring

/-- Mean classical call. -/
def call (a z : ℝ) := r.E fun w => max (D.switch a w - z) 0

lemma call_nn (a z) : 0 ≤ r.call a z := r.E.nn fun _ => le_max_right ..

lemma call_cont (a) : Continuous (r.call a) :=
  r.E.continuous fun _ => (continuous_const.sub continuous_id).max continuous_const

lemma call_lip (a z t) : r.call a z ≤ r.call a t + |z - t| := by
  rw [call, call, ← r.E_const |z - t|, ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..) (abs_nonneg _))
  linear_combination le_max_left (D.switch a w - t) 0 + neg_le_abs (z - t)

variable (n : ℕ) {c a : ℝ}

def voices (c : ℝ) (x : r.Tan) := 𝔼 i, r.P n (some i) c x

lemma voices_double (hc : 0 < c) (x) : r.voices n (2*c) x ≤ r.voices n c x :=
  avg_le fun i => r.P_double n i hc x

@[simp] lemma voices_bot (c) : r.voices n c ⊥ = 0 := by simp [voices]

/-- The submodular part. -/
def H (c a : ℝ) (x : r.Tan) :=
  r.h x / c - a * θ p * r.P n none (a*c) x - ρ p * r.voices n c x

/-- Tangent regret at scale c with multiplier a. -/
def Q (c a z : ℝ) (x : r.Tan) :=
  r.H n c a x + z * r.ν none x + r.call a z

lemma H_one (c x) :
    r.H n c 1 x =
      r.h x / c - θ p * r.P n none c x - ρ p * (𝔼 i, r.P n (some i) c x) := by
  rw [H, one_mul, one_mul, voices]

lemma H_sub (hc : 0 < c) (ha : 0 < a) : Submod (r.H n c a) := by
  have h := r.shock_sub n hc ((D.probe_cap none).dil a) (fun i => D.probe_cap (some i))
  simp only [r.resp_dil n none hc ha (D.probe_cap _), ← mul_assoc, mul_comm (θ p) a] at h
  exact h

lemma Q_sub (hc : 0 < c) (ha : 0 < a) (z) : Submod (r.Q n c a z) := by
  intro x y
  unfold Q
  linear_combination r.H_sub n hc ha x y + z * (r.ν none).add x y

lemma Q_bot (c a z) : r.Q n c a z ⊥ = r.call a z := by simp [Q, H]

lemma Q_top (hc : 0 < c) (ha : 0 < a) (z) :
    r.Q n c a z ⊤ = z + r.call a z := by
  simp [Q, H, P_top _ _ _ (mul_pos ha hc), voices, P_top _ _ _ hc]

lemma Q_high (c) {z} (hz : M p ≤ z) : r.Q n c 1 z ⊥ = 0 := by
  rw [Q_bot, call]
  exact (r.E.congr (g := fun _ => 0) fun w =>
    max_eq_right (sub_nonpos.mpr ((D.switch_bound w).2.trans hz))).trans r.E.zero

lemma Q_low (hc : 0 < c) {z} (hz : z ≤ -M p) : r.Q n c 1 z ⊤ = 0 := by
  have e : r.call 1 z = r.E (fun w => D.switch 1 w - z) :=
    r.E.congr fun w => max_eq_left (sub_nonneg.mpr (hz.trans (D.switch_bound w).1))
  rw [r.Q_top n hc one_pos, e, Read.sub, E_switch, E_const]
  ring

lemma Q_cont (c a x) : Continuous fun z => r.Q n c a z x :=
  (continuous_const.add (continuous_id.mul continuous_const)).add (r.call_cont _)

lemma ν_root_le (x) : r.ν none x ≤ 1 := ((r.ν none).mono le_top).trans_eq r.ν_total

lemma Q_lip (c a z t x) :
    r.Q n c a z x ≤ r.Q n c a t x + 2 * |z - t| := by
  unfold Q
  have h := mul_le_mul (le_abs_self (z - t)) (r.ν_root_le x) (r.ν_nn none x) (abs_nonneg _)
  linear_combination h + r.call_lip a z t

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
