module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Scales

/-! Charge and squared-norm ledger. Both linear in step count; incompatible
at the cap by Cauchy-Schwarz. The cold-hot cycle takes huge radius but has no
harmful energy contribution. Projection allows tiny errors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station

variable (e : Station P)

/-- Cycle radius. -/
def cycle : ℝ := e.H ^ 40

/-- Entries are charge and norm (not squared). -/
structure Ledger (n : ℕ) (q x : ℝ) : Prop where
  le_cap : n ≤ e.cap
  charge : n/e.H - e.H ^ 7 ≤ q
  energy : x ^ 2 ≤ (n + 1 : ℝ) * e.H ^ 11

namespace Healthy

variable {e} (h : e.Healthy) {n : ℕ} {q x : ℝ}
include h

lemma cycle_pos : 0 < e.cycle := pow_pos h.pos _

lemma zero_ledger (hx : 0 ≤ x) (hx' : x ≤ e.H ^ 5 + 1) (hq : |q| ≤ x * e.H) :
    e.Ledger 0 q x := by
  constructor
  · exact Nat.zero_le _
  · have g := mul_le_mul_of_nonneg_right hx' h.pos.le
    push_cast
    rw [zero_div]
    linarith only [(abs_le.mp hq).1, g, h.gain 6 7, h.mono (by decide : 1 ≤ 6), h.pos]
  · have u : x ≤ 2 * e.H ^ 5 := by linarith only [hx', h.unit 5]
    have g := pow_le_pow_left₀ hx u 2
    push_cast
    linarith only [g, h.gain 10 11, h.unit 10]

lemma n_le (hn : n ≤ e.cap) : (n : ℝ) + 1 ≤ 2 * e.H ^ 20 := by
  have g : (n : ℝ) ≤ e.cap := by exact_mod_cast hn
  rw [cap_eq] at g
  linarith only [g, h.unit 20]

lemma energy_le (hn : n ≤ e.cap) :
    (n + 1 : ℝ) * e.H ^ 11 ≤ 2 * e.H ^ 31 :=
  (mul_le_mul_of_nonneg_right (h.n_le hn) (pow_nonneg h.pos.le _)).trans_eq (by ring)

lemma norm_le (hn : n ≤ e.cap) (hx : x ^ 2 ≤ (n + 1 : ℝ) * e.H ^ 11) :
    x ≤ e.H ^ 16 := by
  have g := hx.trans (h.energy_le hn)
  apply le_of_sq_le_sq _ (pow_nonneg h.pos.le _)
  linarith only [g, h.gain 31 32, h.unit 31]

lemma strict (r : e.Ledger n q x) (hq : |q| ≤ x * e.H) :
    n < e.cap := by
  apply lt_of_le_of_ne r.le_cap
  rintro rfl
  have g := ((le_abs_self _).trans hq).trans
    (mul_le_mul_of_nonneg_right (h.norm_le r.le_cap r.energy) h.pos.le)
  have j := r.charge
  rw [cap_eq, show e.H ^ 20 / e.H = e.H ^ 19 by
    rw [div_eq_iff h.pos.ne']; ring] at j
  linarith only [g, j, h.gain 7 19, h.gain 17 19, h.unit 19]

variable {E Q a : ℝ}

lemma error (hn : n ≤ e.cap) (hE : E ≤ (n + 1 : ℝ) * e.H ^ 11 + e.H ^ 2) :
    E / (2 * e.cycle) ≤ 1/e.H := by
  have g : E ≤ e.H ^ 39 := by
    linarith only [hE, h.energy_le hn, h.gain 31 39, h.gain 2 39, h.unit 39]
  rw [div_le_div_iff₀ (mul_pos (by norm_num) h.cycle_pos) h.pos, cycle]
  linarith only [mul_le_mul_of_nonneg_right g h.pos.le, h.unit 40]

lemma cycle_sq (ha : 0 ≤ a) (hE : E ≤ (n + 1 : ℝ) * e.H ^ 11 + e.H ^ 2)
    (hQ : - e.H ^ 7 ≤ Q) :
    E - 2 * P.Δ a * Q + P.d * P.Δ a ^ 2 + 1 ≤ ((n+1:ℝ) + 1) * e.H ^ 11 := by
  have s := (mul_le_mul_of_nonneg_left (neg_le.mp hQ) (P.Δ_pos a).le).trans
    (mul_le_mul_of_nonneg_right (P.Δ_le ha) (pow_nonneg h.pos.le 7))
  have g := mul_le_mul h.dim_le (pow_le_one₀ (P.Δ_pos a).le (P.Δ_le ha))
    (sq_nonneg _) h.pos.le
  linarith only [s,g,hE,h.gain 0 11,h.gain 1 11,h.gain 2 11,h.gain 7 11,h.unit 11]

lemma sq_step {x' : ℝ} (hn : n ≤ e.cap) (hx : x ^ 2 + 1 ≤ (n + 1 : ℝ) * e.H ^ 11)
    (h0 : 0 ≤ x') (hs : x' ≤ x + 1/e.H ^ 24) :
    x' ^ 2 ≤ (n + 1 : ℝ) * e.H ^ 11 := by
  have u := h.norm_le hn (le_trans (by linarith : x ^ 2 ≤ x ^ 2 + 1) hx)
  have p := pow_pos h.pos 24
  have l : 1/e.H ^ 24 ≤ 1 := (div_le_one p).mpr (h.unit 24)
  have g : (2 * x + 1/e.H ^ 24) * (1/e.H ^ 24) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_one p]
    linarith only [l, u, h.gain 16 24, h.unit 16]
  linarith only [g, pow_le_pow_left₀ h0 hs 2, hx]

/-- Insert local energy gain followed by projection error. -/
theorem step_ledger (r : e.Ledger n q x) (hq : |q| ≤ x * e.H)
    (ha : 0 ≤ a) {q₁ x₁ q' x' : ℝ} (h0 : 0 ≤ x')
    (hE : E ≤ x ^ 2 + e.H ^ 2)
    (hQ : q + (goal a + 3/e.H) - E / (2 * e.cycle) ≤ Q)
    (h₁ : Q - P.d * P.Δ a ≤ q₁)
    (h₂ : x₁ ^ 2 ≤ E - 2 * P.Δ a * Q + P.d * P.Δ a ^ 2)
    (hu : q₁ ≤ q' + 1/e.H)
    (hv : x' ≤ x₁ + 1/e.H ^ 24) :
    e.Ledger (n+1) q' x' := by
  have hn : n+1 ≤ e.cap := h.strict r hq
  have g := hE.trans (by gcongr; exact r.energy : _ ≤ (n+1:ℝ)*e.H^11 + e.H^2)
  have t := h.error r.le_cap g
  rw [show 3/e.H = 3 * (1/e.H) by ring] at hQ
  have v : - e.H ^ 7 ≤ Q := by
    have p : 0 ≤ (n:ℝ) / e.H := div_nonneg (by positivity) h.pos.le
    linarith only [p,hQ,t,r.charge,goal_pos a,one_div_pos.mpr h.pos]
  refine ⟨hn, ?_, h.sq_step hn ?_ h0 hv⟩
  · push_cast
    rw [add_div]
    rw [P.Δ_eq] at h₁
    linarith only [h₁,hQ,t,r.charge,hu]
  · push_cast
    linarith only [h₂, h.cycle_sq ha g v]

end Healthy
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
