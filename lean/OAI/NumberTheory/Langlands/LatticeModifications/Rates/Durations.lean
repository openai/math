module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Response
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Response estimates from CAT(0) comparison

Paper 4, §§36–37 (rates:duration; rates:threshold; rates:width).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X] {T S : ℝ}

/-- Lipschitz bound in the endpoint. -/
theorem abs_response_sub_le (x y o b : X) (hT : 0 < T) :
    |response x T o b - response y T o b| ≤ dist o b * dist x y / T := by
  unfold response
  rw [← sub_div, abs_div, abs_of_pos (mul_pos two_pos hT), mul_comm 2 T, ← div_div,
    div_right_comm]
  gcongr
  rw [div_le_iff₀ two_pos, mul_comm _ 2, ← mul_assoc]
  convert! CAT0.abs_quadrilateral o b y x using 1
  · congr 1
    ring
  · rw [dist_comm y x]

/-- Upper comparison when shortening. -/
theorem response_le_short (x o b : X) (hS : 0 < S) (hST : S ≤ T) :
    response x T o b ≤ response (interp o x (S/T)) S o b +
      (1 - S/T) * dist o b ^ 2 / (2*S) := by
  have hT := hS.trans_le hST
  have hr := (div_pos hS hT).le
  have hr' := (div_le_one hT).mpr hST
  unfold response
  rw [dist_comm o (interp ..), dist_comm b (interp ..), dist_interp_left _ _ hr hr',
    dist_comm b x, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    (2*T) * dist_interp_sq_le o x b hr hr'

-- Append from `z` to `x`, giving weight `1-r` to that part and
-- weight `r*u` to the first part. No division by `1-r`.
private theorem append_sq (x o b : X) {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : 0 ≤ u) :
    u*r * dist b x ^ 2 ≤
      (1-r+u*r) * (dist b (interp o x r) ^ 2 + u*r*(1-r)*dist o x ^ 2) := by
  set z := interp o x r
  calc
    _ ≤ u*r * (dist b z + dist z x) ^ 2 := by
      gcongr
      exact dist_triangle _ _ _
    _ ≤ _ := by
      have h1 := sub_nonneg.mpr hr'
      rw [show dist z x = _ from dist_interp_right o x hr hr']
      linear_combination (1-r) * sq_nonneg (dist b z - u*r * dist o x)

-- Work in homogeneous units by multiplying the response through by twice S.
/-- Lower comparison after shortening, reserving a time fraction `t` of the
short path. For `t=0` this is monotonicity. -/
theorem le_response_reserving (x o b : X) (hS : 0 < S) (hST : S ≤ T)
    {t : ℝ} (ht : t < 1) {z : X} (hz : z = interp o x (S/T)) :
    t * dist o z ^ 2 +
        (1-t*(S/T)) * (dist o z ^ 2 - dist b z ^ 2 / (1-t)) ≤
      2*S * response x T o b := by
  have hT := hS.trans_le hST
  have heq : 2*S * response x T o b = (S/T) * (dist o x ^ 2 - dist b x ^ 2) := by
    unfold response
    field_simp
  rw [heq]
  have hr := (div_pos hS hT).le
  have hr' := (div_le_one hT).mpr hST
  generalize S/T = r at *
  rw [hz, dist_comm o (interp ..), dist_interp_left o x hr hr']
  have h1 := sub_pos.mpr ht
  rw [← mul_le_mul_iff_right₀ h1]
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    append_sq x o b hr hr' h1.le

theorem short_le_response (x o b : X) (hS : 0 < S) (hST : S ≤ T) :
    response (interp o x (S/T)) S o b ≤ response x T o b := by
  rw [response, div_le_iff₀ (by positivity), mul_comm]
  simpa using le_response_reserving x o b hS hST zero_lt_one rfl

/-- Changing duration and perturbing the endpoint (`rates:duration`). -/
theorem response_duration (x y o b : X) (hS : 0 < S) (hST : S ≤ T) :
    - (dist o b * dist (interp o x (S/T)) y / S) ≤ response x T o b - response y S o b ∧
    response x T o b - response y S o b ≤
      dist o b * dist (interp o x (S/T)) y / S + (1 - S/T) * dist o b ^ 2 / (2*S) := by
  obtain ⟨l,u⟩ := abs_le.mp (abs_response_sub_le (interp o x (S/T)) y o b hS)
  constructor
  · exact l.trans <| sub_le_sub_right (short_le_response x o b hS hST) _
  · linear_combination u + response_le_short x o b hS hST

/-- Response against a probe following a comparison chord partway.
Gives both the delivery estimate in `rates:threshold` and the sharper
spectator estimate in `rates:width` (take `y` with active coordinate
unchanged, paying for this by triangle inequality in `dist y z`). -/
theorem le_response_short (x o y : X) (hS : 0 < S) (hST : S ≤ T)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) {z : X} (hz : z = interp o x (S/T)) :
    t * (dist o z ^ 2 + (1-t*(S/T)) * (dist o y ^ 2 - dist y z ^ 2 / (1-t))) ≤
      2*S * response x T o (interp o y t) := by
  apply le_trans _ (le_response_reserving x o (interp o y t) hS hST ht' hz)
  have hT := hS.trans_le hST
  have hn : 0 ≤ 1 - t*(S/T) := sub_nonneg.mpr <|
    (mul_le_of_le_one_right ht ((div_le_one hT).mpr hST)).trans ht'.le
  have h1 := sub_pos.mpr ht'
  generalize (1-t*(S/T)) = c at hn ⊢
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    c / (1-t) * dist_interp_sq_le o y z ht ht'.le

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
