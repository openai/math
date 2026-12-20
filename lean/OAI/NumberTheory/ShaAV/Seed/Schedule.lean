module

public import OAI.NumberTheory.ShaAV.SF.Base

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness Real

variable (u : ParamV)

/-- Packet order for a switch. -/
def ordSw : ℕ := Param.pow2Aux ((29900 + 30000 * u.dim) * u.t)

/-- Hypersurface degree. -/
def ell : ℕ := ordSw u * u.r ^ 100

lemma ell_ordSw :
    (ell u : ℝ) = ordSw u * u.X ^ 100 := by
  rw [ell, Nat.cast_mul, Nat.cast_pow]; rfl

@[money_add ell] lemma ell_eq : (ell u : ℝ) = u.P ^ 300 := by
  have e : ordSw u = u.r ^ (29900 + 30000 * u.dim) := by
    rw [u.r_eq, ← pow_mul, Nat.mul_comm]
    exact (Param.pow2Aux _).2
  rw [ell_ordSw, e, Nat.cast_pow, u.P_eq, ← pow_mul]
  change u.X ^ _ * _ = _
  rw [← pow_add]
  congr 1
  ring

attribute [money_add ordSw] ell_ordSw

lemma ordSw_pos : 0 < ordSw u := by money

lemma ordSw_le : ordSw u ≤ ell u := by money

lemma ell_pos : 0 < ell u := by money

lemma cost_identity : u.P * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) = 1 := by
  have ho : (ordSw u : ℝ) ≠ 0 := by money
  have hx := u.X_pos.ne'
  rw [u.P_eq, ell_ordSw, ← div_div, div_self ho,
    Nat.add_comm 1 u.dim, pow_mul, div_pow, one_pow]
  field_simp

lemma freq_identity :
    (u.X ^ 100 / u.P) * (ell u : ℝ) ^ u.dim = (ordSw u : ℝ) ^ u.dim := by
  have hx := u.X_pos.ne'
  rw [ell_ordSw, mul_pow, u.P_eq, pow_mul, pow_add, pow_one]
  field_simp

/-- Slack per ordinary packet (including the majority packet). -/
@[money_unfold] def loss : ℝ := (u.P ^ 210)⁻¹

lemma major_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - loss u) * (ell u : ℝ) ^ u.dim ≤ ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  have hℓ : (0 : ℝ) < ell u := by money only
  have h : c ≤ ell u := by money
  rw [Nat.cast_sub h, ← le_div_iff₀ (pow_pos hℓ _), ← div_pow,
    sub_div, div_self hℓ.ne', sub_eq_add_neg (1 : ℝ) ((c:ℝ) / _)]
  refine le_trans ?_ (one_add_mul_le_pow (by money) _)
  rw [mul_neg, ← sub_eq_add_neg, sub_le_sub_iff_left]
  money

lemma ordinary_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - (u.P ^ 200)⁻¹ + loss u) * (ell u : ℝ) ^ u.dim ≤
      ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  refine le_trans ?_ (major_fraction u hc)
  exact mul_le_mul_of_nonneg_right (by money only) (by positivity)

lemma switch_fraction :
    (u.f + loss u) * (ell u : ℝ) ^ u.dim ≤ (ordSw u : ℝ) ^ u.dim := by
  rw [← freq_identity]
  exact mul_le_mul_of_nonneg_right (by money) (by positivity)

/-- Fraction in the majority orbit hitting a fixed mark. -/
lemma fraction_inter {α : Type*} {A B T : Set α}
    (hT : T.Finite) (ha : A ⊆ T) (hb : B ⊆ T)
    {r s : ℝ} (hr : 0 ≤ r)
    (hac : (1 - s) * T.ncard ≤ A.ncard)
    (hbc : (r + s) * T.ncard ≤ B.ncard) :
    r * A.ncard ≤ (A ∩ B).ncard := by
  have eq := Set.ncard_union_add_ncard_inter A B (hT.subset ha) (hT.subset hb)
  have le := Set.ncard_le_ncard (Set.union_subset ha hb) hT
  have e : (A.ncard : ℝ) + B.ncard ≤ T.ncard + (A ∩ B).ncard := by
    exact_mod_cast show A.ncard + B.ncard ≤ T.ncard + (A ∩ B).ncard by omega
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_ncard ha hT)) hr) ?_
  linarith only [e, hac, hbc]

end SAV.Approx
