module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Area estimate for sharp stability

The two-triangle lower bound and the integration-by-parts upper
bound in `packet-A3-stability` of Paper 8. Use finite differences
of the two envelopes rather than their a.e. derivatives: this
needs the two supporting slopes to be coupled **at each argument**
(as is available there), but not individually optimal among all
possible support slopes.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stability

/-- Coupled supports; `R` and `r` are negatives of supporting slopes. -/
structure Supports (L X R r : ℝ → ℝ) (ε : ℝ) : Prop where
  left (s t : ℝ) : L s - (t-s) * R s ≤ L t
  right (s t : ℝ) : X s - (t-s) * r s ≤ X t
  cross (s : ℝ) : L s + s * R s ≤ r s + ε

namespace Supports

variable {L X R r : ℝ → ℝ} {ε : ℝ}
  (h : Supports L X R r ε)

private def pot (L X : ℝ → ℝ) (ε t : ℝ) := t * L t - X t + ε*t

local notation "P" => pot L X ε
include h

/-- Twice area under any affine lower support bounded by potential change. -/
private theorem trap {m b : ℝ} (low : ∀ t, m - t*b ≤ L t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (t-s) * ((m-s*b)+(m-t*b)) ≤ P t - P s := by
  have iter (n : ℕ) :
      (t-s) * ((m-s*b)+(m-t*b)) + (t-s)*(1/2)^n*(r t-r s) ≤ P t - P s := by
    induction n generalizing s t with
    | zero =>
        -- left support for L, right support for X
        have ht := sub_nonneg.mpr hst
        rw [pow_zero]
        unfold pot
        linarith only [mul_le_mul_of_nonneg_left (h.left s t) hs,
          h.right t s, mul_le_mul_of_nonneg_left (h.cross s) ht,
          mul_le_mul_of_nonneg_left (low s) ht, mul_le_mul_of_nonneg_left (low t) ht]
    | succ n ih =>
        have hm : s ≤ (s+t)/2 := by linarith
        have ht : (s+t)/2 ≤ t := by linarith
        rw [pow_succ]
        linarith only [ih hs hm, ih (hs.trans hm) ht]
  have dec : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim := ((dec.const_mul (t-s)).mul_const (r t-r s)).const_add
    ((t-s)*((m-s*b)+(m-t*b)))
  simpa using le_of_tendsto lim (Eventually.of_forall iter)

theorem triangles {a δ b m : ℝ}
    (base : ∀ t, 0 ≤ L t) (top : ∀ t, a - t ≤ L t) (low : ∀ t, m - t*b ≤ L t)
    (left : X 0 ≤ a^2 + δ) (right : L 1 ≤ X 1)
    (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (b0 : 0 ≤ b) (b1 : b ≤ 1) (ma : m ≤ a) (mb : m ≤ b) :
    0 ≤ ε+δ ∧ m - a*b ≤ Real.sqrt ((ε+δ)*b*(1-b)) := by
  have z {s} (hs : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ P 1 - P s := by
    simpa using h.trap (m := 0) (b := 0) (by simpa) hs h1
  have ramp {t} (ht : 0 ≤ t) :
      t*(a+(a-t)) ≤ P t - P 0 := by
    simpa using h.trap (m := a) (b := 1) (by simpa using top) le_rfl ht
  have ceiling : P 1 - P 0 ≤ a^2 + (ε+δ) := by
    unfold pot
    linarith only [left,right]
  constructor
  · linarith only [ramp a0, z a0 a1, ceiling]
  by_cases c : m ≤ a*b
  · exact (sub_nonpos.mpr c).trans (Real.sqrt_nonneg _)
  push Not at c
  have pos : 0 < b := by
    rcases b0.eq_or_lt with rfl|h'
    · linarith
    exact h'
  have lt : 0 < 1-b := by
    rcases b1.eq_or_lt with rfl|h'
    · linarith
    exact sub_pos.mpr h'
  let l := (a-m)/(1-b)
  let u := m/b
  have l0 : 0 ≤ l := div_nonneg (sub_nonneg.mpr ma) lt.le
  have la : l ≤ a := (div_le_iff₀ lt).mpr (by linarith)
  have au : a ≤ u := (le_div_iff₀ pos).mpr c.le
  have u1 : u ≤ 1 := (div_le_iff₀ pos).mpr (by simpa)
  have area :
      l*(a+(a-l)) + (u-l)*((m-l*b)+(m-u*b)) - a^2 ≤ ε+δ := by
    linarith only [ramp l0, h.trap low l0 (la.trans au), z (a0.trans au) u1, ceiling]
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right area b0) lt.le)
  exact le_of_eq (by unfold l u; field_simp; ring)

end Supports

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stability
