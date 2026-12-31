module

public import OAI.NumberTheory.Langlands.Normal.Tail
import Mathlib.Tactic.LinearCombination

/-!
# A pole overshoot bound

Auxiliary estimate for Paper 4, §35. We do not need a sharp bound.
For a correlated Gaussian pair we estimate a positive residual on a
very rare halfspace, uniformly in how rare it is -- a logarithmic loss
in the threshold would be problematic.

Instead of explicitly conditioning, we adjust the slope of a testing
halfspace. The positive residual is bounded by a rescaled positive
part on this slightly tilted halfspace. Only one-dimensional Mills
bounds are needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real Normal

-- Standard-deviation s, threshold k+A/k
private theorem call_est {s k A : ℝ}
    (s1 : 1 ≤ s) (hk : 1 ≤ k)
    (small : (s - 1)*k^2 ≤ 1) (ha : 0 ≤ A) :
    let x := (k+A/k)/s
    k * (s * (density x - x * tail x)) ≤ 16 * exp (1-A/2) * tail k := by
  set x := (k+A/k)/s
  change k * (s * (density x - x * tail x)) ≤ _
  have hs := zero_lt_one.trans_le s1
  have kp := zero_lt_one.trans_le hk
  have ksq := one_le_pow₀ hk (n := 2)
  have xp : 0 < x := by unfold x; positivity
  have s2 : s ≤ 2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos kp)).mp
    linarith
  have kx : k ≤ 2*x := by
    calc
      _ ≤ s*x := by unfold x; rw [mul_div_cancel₀ _ hs.ne']; exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by gcongr
  have expBound : -(x^2) / 2 ≤ (1-A/2) + (-(k^2) / 2) := by
    have lin : A/2 - 1 ≤ k*(x-k) := by
      apply (mul_le_mul_iff_left₀ hs).mp
      have cross : k*x*s = k^2 + A := by unfold x; field_simp
      linear_combination small - cross + s1 + (A/2)*s2
    linear_combination lin + sq_nonneg (x-k)/2
  have dens : density x ≤ exp (1-A/2) * density k := by
    rw [density,density,mul_left_comm, ← exp_add]
    gcongr
  have quot := leading_le_tail_mul xp
  have cc : x * (density x - x * tail x) ≤ tail x := by
    rw [leading] at quot
    linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) x^2*quot
  have ratio : leading k ≤ 2 * tail k := by
    apply (leading_le_tail_mul kp).trans
    rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (tail_pos k).le
    linarith [inv_le_one_of_one_le₀ ksq]
  have tail_x := tail_pos x
  calc
    _ = s * (k * (density x - x * tail x)) := by ring
    _ ≤ s * (2 * tail x) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply (mul_le_mul_iff_left₀ xp).mp
      linear_combination k*cc + tail x*kx
    _ ≤ 2 * (2 * (density x / x)) := by
      gcongr
      exact tail_le_leading xp
    _ ≤ 2 * (2 * ((exp (1-A/2) * density k)/(k/2))) := by
      have dn := density_pos x
      have dn' := density_pos k
      have : k/2 ≤ x := by linarith
      gcongr
    _ = (8 * exp (1-A/2)) * leading k := by unfold leading; ring
    _ ≤ _ := by linear_combination (8 * exp (1-A/2))*ratio

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {k A e c w : ℝ} {S T : Ω → ℝ}

/-- Overshoot at a remote tail, given the Gaussian positive-part
formula in the amplifying direction. Here `c` is the covariance between
`S` and a standardized `T`. Use any positive scale `e` bounding both
the residual standard deviation and `c/k`. Then the standard deviation
`w` in direction `S + (ke-c)T` has the bounds used here. -/
theorem overshoot_of_call
    (meas : Measurable T)
    (hk : 1 ≤ k) (ha : 0 ≤ A) (he : 0 < e) (hc : c ≤ k*e)
    (hw : k*e ≤ w) (hws : w^2 ≤ (k*e)^2 + e^2)
    (int : ∀ t, Integrable (fun x ↦ (S x + (k*e-c) * T x - t)⁺) μ)
    (pospart : ∀ t, (∫ x, (S x + (k*e-c) * T x - t)⁺ ∂μ) =
      w * (density (t/w) - (t/w)*tail (t/w))) :
    (∫ x in {x | k ≤ T x}, (S x - k*c - A*e)⁺ ∂μ)
      ≤ 16 * exp (1-A/2) * e * tail k := by
  -- On T ≥ k, add (ke-c) * (T-k) to the residual
  let t := k*(k*e) + A*e
  apply le_trans (b := (∫ x, (S x + (k*e-c)*T x - t)⁺ ∂μ))
  · rw [← integral_indicator (measurableSet_le measurable_const meas)]
    apply integral_mono_of_nonneg _ (int t)
    · filter_upwards with x
      by_cases h : x ∈ {x | k ≤ T x}
      · rw [Set.indicator_of_mem h]
        change k ≤ T x at h
        apply sup_le_sup_right
        have d := sub_nonneg.mpr hc
        unfold t
        linear_combination (k*e-c)*h
      rw [Set.indicator_of_notMem h]
      exact posPart_nonneg _
    · exact .of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ posPart_nonneg _) _
  -- Normal call in the new direction
  let s := w/(k*e)
  have kp := zero_lt_one.trans_le hk
  have s1 : 1 ≤ s := (one_le_div (by positivity)).mpr hw
  have eq : s*(k*e) = w := div_mul_cancel₀ w (by positivity)
  have ratio : t/w = (k + A/k)/s := by
    rw [← eq]
    have sp := zero_lt_one.trans_le s1
    unfold t
    field_simp
  have small : (s-1)*k^2 ≤ 1 := by
    have ss : s ≤ s^2 := by simpa only [pow_one] using pow_le_pow_right₀ s1 (by decide : 1 ≤ 2)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos he)).mp
    rw [← eq] at hws
    linear_combination hws + (k*e)^2*ss
  rw [pospart t, ratio, ← eq]
  generalize s = s' at *
  linear_combination e * call_est s1 hk small ha

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
