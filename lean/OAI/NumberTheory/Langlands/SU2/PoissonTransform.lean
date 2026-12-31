module

public import OAI.NumberTheory.Langlands.SU2.Poisson
public import OAI.NumberTheory.Langlands.SU2.Classification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OAI.NumberTheory.Langlands.UDual.Schur

/-!
# Fourier transform of the compact-factor density

P2 §U12.4. Instead of identifying Haar measure in angles, handle
the endpoint by the comparison `r * poisson r ≤ poisson 1` off the identity
and Fatou's lemma.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.SU2

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {r : ℝ}

theorem poisson_denom_bound (hr : 0 ≤ r) (u : SU2) :
    (1-r)^2 ≤ 1 - 2*r*u.re + r^2 := by
  nlinarith [u.re_le]

theorem poisson_nonneg (hr : 0 ≤ r) (u : SU2) : 0 ≤ poisson r u :=
  inv_nonneg.mpr ((sq_nonneg _).trans (poisson_denom_bound hr u))

theorem poisson_denom_pos (hr : r ∈ Set.Ico (0 : ℝ) 1) (u : SU2) :
    0 < 1 - 2*r*u.re + r^2 :=
  lt_of_lt_of_le (pow_pos (sub_pos.mpr hr.2) _) (poisson_denom_bound hr.1 u)

theorem poisson_denom_pos_one {u : SU2} (hu : u ≠ 1) :
    0 < 1 - 2*1*u.re + 1^2 := by
  have h : u.re < 1 := lt_of_le_of_ne u.re_le (mt u.re_eq_one.mp hu)
  linarith

@[fun_prop] theorem measurable_poisson (r : ℝ) : Measurable (poisson r) := by
  unfold poisson
  have := continuous_re.measurable
  fun_prop

theorem continuous_poisson (hr : r ∈ Set.Ico (0 : ℝ) 1) : Continuous (poisson r) :=
  Continuous.inv₀ (by fun_prop) fun u => (poisson_denom_pos hr u).ne'

theorem norm_sym_char_le (n : ℕ) (u : SU2) :
    ‖(sym n).char u‖ ≤ n + 1 := by
  rw [← irrep_char]
  have h : ‖(irrep n).char u‖ ≤ ((irrep n).dim : ℝ) :=
    (irrep n).urep.norm_char_le u
  simpa only [irrep_dim, Nat.cast_add, Nat.cast_one] using h

private theorem summable_bound (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable fun n : ℕ => r ^ n * (n + 1 : ℝ) := by
  have h : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr.1] using hr.2
  apply ((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
    (summable_geometric_of_norm_lt_one h)).congr
  intro n
  ring

private theorem term_bound (hr : 0 ≤ r) (n : ℕ) (u : SU2) :
    ‖(r : ℂ) ^ n * (sym n).char u‖ ≤ r ^ n * (n + 1 : ℝ) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (norm_sym_char_le n u) (pow_nonneg hr _)

theorem hasSum_poisson (hr : r ∈ Set.Ico (0 : ℝ) 1) (u : SU2) :
    HasSum (fun n : ℕ => (r : ℂ) ^ n * (sym n).char u) (poisson r u : ℂ) := by
  let f (n : ℕ) := (r : ℂ) ^ n * (sym n).char u
  obtain ⟨s, hs⟩ : Summable f :=
    (summable_bound hr).of_norm_bounded (fun n => term_bound hr.1 n u)
  let a := (2 * r * u.re : ℂ)
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = a := by simp [f, char_sym_one, a]; ring
  have h₁ : HasSum (fun n => f (n+1)) (s - 1) := by
    rw [hasSum_nat_add_iff]
    simpa [hf₀]
  have h₂ : HasSum (fun n => f (n+2)) (s - (1+a)) := by
    rw [hasSum_nat_add_iff]
    simpa [Finset.sum_range_succ, hf₀, hf₁]
  have he : a * (s - 1) = s - (1+a) + (r : ℂ)^2 * s := by
    refine (h₁.mul_left a).unique ?_
    apply (h₂.add (hs.mul_left ((r : ℂ)^2))).congr_fun
    intro n
    simp only [f, a, pow_add]
    linear_combination ((r : ℂ)^n * (r : ℂ)^2) * char_sym_step n u
  suffices (poisson r u : ℂ) = s from this.symm ▸ hs
  rw [poisson, Complex.ofReal_inv]
  apply inv_eq_of_mul_eq_one_right
  push_cast
  change (1-a+_) * s = 1
  linear_combination -he

private theorem integral_poisson_lt
    (hr : r ∈ Set.Ico (0 : ℝ) 1) {F : SU2 → ℂ}
    (hF : Continuous F) (k : ℕ) (b : ℂ)
    (h : ∀ n, ∫ u, (sym n).char u * F u ∂haarProb SU2 = if n = k then b else 0) :
    ∫ u, (poisson r u : ℂ) * F u ∂haarProb SU2 = (r : ℂ) ^ k * b := by
  obtain ⟨C, hC⟩ := (isCompact_range hF.norm).bddAbove
  have hi : HasSum (fun n => ∫ u, (r : ℂ) ^ n * (sym n).char u * F u ∂haarProb SU2)
      (∫ u, (poisson r u : ℂ) * F u ∂haarProb SU2) := by
    apply hasSum_integral_of_dominated_convergence (fun (n : ℕ) _ => r^n * (n+1 : ℝ) * C)
    · intro n
      exact ((continuous_const.mul (continuous_char_sym n)).mul hF).aestronglyMeasurable
    · intro n
      refine .of_forall (fun u => ?_)
      rw [norm_mul]
      exact mul_le_mul (term_bound hr.1 n u) (hC (Set.mem_range_self u)) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hr.1 n) (by positivity))
    · exact .of_forall (fun _ => (summable_bound hr).mul_right C)
    · exact integrable_const _
    · exact .of_forall (fun u => (hasSum_poisson hr u).mul_right _)
  rw [← hi.tsum_eq]
  simp_rw [mul_assoc, integral_const_mul, h, mul_ite, mul_zero]
  simp

private theorem orth (n k : ℕ) :
    ∫ u, (sym n).char u * (sym k).char u ∂haarProb SU2 = if n = k then 1 else 0 := by
  classical
  have hc (u) : conj ((irrep k).char u) = (irrep k).char u :=
    real_char (irrep k).urep u
  rw [← irrep_char, ← irrep_char]
  simpa only [hc, irrep_injective.eq_iff] using (irrep n).char_orthonormal (irrep k)

private theorem mass_lt (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∫ u, poisson r u ∂haarProb SU2 = 1 := by
  have h := integral_poisson_lt hr (continuous_char_sym 0) 0 1 (fun n => orth n 0)
  simpa [integral_complex_ofReal] using h

private theorem exists_seq :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Set.Ico 0 1) ∧ Tendsto s atTop (𝓝 1) := by
  obtain ⟨s, _, hs, ht⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  exact ⟨fun n => max (s n) 0, fun n => ⟨le_max_right _ _, max_lt (hs n) zero_lt_one⟩,
    by simpa using ht.max (tendsto_const_nhds (x := (0 : ℝ)))⟩

theorem ae_ne_one : ∀ᵐ u ∂haarProb SU2, u ≠ 1 := by simp [ae_iff]

private theorem tendsto_poisson {s : ℕ → ℝ} (ht : Tendsto s atTop (𝓝 1)) :
    ∀ᵐ u ∂haarProb SU2, Tendsto (fun n => poisson (s n) u) atTop (𝓝 (poisson 1 u)) := by
  filter_upwards [ae_ne_one] with u hu
  unfold poisson
  exact ((tendsto_const_nhds.sub ((ht.const_mul 2).mul_const u.re)).add (ht.pow 2)).inv₀
    (poisson_denom_pos_one hu).ne'

private theorem integ_lt (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (poisson r) (haarProb SU2) :=
  (continuous_poisson hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_poisson (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (poisson r) (haarProb SU2) := by
  rcases lt_or_eq_of_le hr.2 with h | rfl
  · exact integ_lt ⟨hr.1, h⟩
  obtain ⟨s, hs, ht⟩ := exists_seq
  refine ⟨(measurable_poisson _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall <| poisson_nonneg zero_le_one)).mpr ?_⟩
  calc
    _ = ∫⁻ u, liminf (fun n => ENNReal.ofReal (poisson (s n) u)) atTop ∂haarProb SU2 := by
      apply lintegral_congr_ae
      filter_upwards [tendsto_poisson ht] with u hu
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hu).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ u, ENNReal.ofReal (poisson (s n) u) ∂haarProb SU2) atTop :=
      lintegral_liminf_le (fun n => (measurable_poisson _).ennreal_ofReal)
    _ < _ := by
      have he (n) := ofReal_integral_eq_lintegral_ofReal (integ_lt (hs n))
        (.of_forall (poisson_nonneg (hs n).1))
      simp [← he, mass_lt (hs _)]

theorem mul_poisson_le_one_endpoint (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {u : SU2} (hu : u ≠ 1) : r * poisson r u ≤ poisson 1 u := by
  rw [poisson, poisson, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (poisson_denom_pos hr u) (poisson_denom_pos_one hu)]
  nlinarith [sq_nonneg (1-r)]

theorem integral_poisson_of_test
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {F : SU2 → ℂ}
    (hF : Continuous F) (k : ℕ) (b : ℂ)
    (h : ∀ n, ∫ u, (sym n).char u * F u ∂haarProb SU2 = if n = k then b else 0) :
    ∫ u, (poisson r u : ℂ) * F u ∂haarProb SU2 = (r : ℂ) ^ k * b := by
  rcases lt_or_eq_of_le hr.2 with hr' | rfl
  · exact integral_poisson_lt ⟨hr.1,hr'⟩ hF k b h
  obtain ⟨s, hs, ht⟩ := exists_seq
  obtain ⟨C, hC⟩ := (isCompact_range hF.norm).bddAbove
  have hlim :
      Tendsto (fun n => ∫ u, (s n : ℂ) * ((poisson (s n) u : ℂ) * F u) ∂haarProb SU2)
        atTop (𝓝 (∫ u, (poisson 1 u : ℂ) * F u ∂haarProb SU2)) := by
    apply tendsto_integral_of_dominated_convergence (fun u => poisson 1 u * C)
    · intro n
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_poisson (hs n))).mul hF)).aestronglyMeasurable
    · exact (integrable_poisson hr).mul_const _
    · intro n
      filter_upwards [ae_ne_one] with u hu
      rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hs n).1, Real.norm_of_nonneg (poisson_nonneg (hs n).1 u)]
      exact mul_le_mul (mul_poisson_le_one_endpoint (hs n) hu) (hC (Set.mem_range_self u))
        (norm_nonneg _) (poisson_nonneg zero_le_one u)
    · filter_upwards [tendsto_poisson ht] with u hu
      simpa using ht.ofReal.mul (hu.ofReal.mul_const (F u))
  apply tendsto_nhds_unique hlim
  simp_rw [integral_const_mul, integral_poisson_lt (hs _) hF k b h]
  simpa using ht.ofReal.mul ((ht.ofReal.pow k).mul_const b)

theorem integral_poisson_char (hr : r ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∫ u, (poisson r u : ℂ) * (sym k).char u ∂haarProb SU2 = (r : ℂ) ^ k := by
  simpa using integral_poisson_of_test hr (continuous_char_sym k) k 1 (fun n => orth n k)

theorem integral_poisson (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, poisson r u ∂haarProb SU2 = 1 := by
  simpa [integral_complex_ofReal] using integral_poisson_char hr 0

theorem probability_poissonMeasure (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (poissonMeasure r) := by
  constructor
  rw [poissonMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_poisson hr)
      (.of_forall (poisson_nonneg hr.1)), integral_poisson hr, ENNReal.ofReal_one]

private theorem char_mul_entry (X Y : UDual SU2) (i j : Fin Y.dim) [Decidable (Y = X)] :
    ∫ u, X.char u * Y.ρ u i j ∂haarProb SU2 =
    if Y = X then (if i = j then (Y.dim : ℂ)⁻¹ else 0) else 0 := by
  have he (u) : X.char u * Y.ρ u i j =
      ∑ l, Y.ρ u i j * conj (X.ρ u l l) := by
    have hchar : conj (X.char u) = X.char u := real_char X.urep u
    rw [mul_comm, ← hchar]
    change Y.ρ u i j * conj (∑ l, X.ρ u l l) = _
    rw [map_sum, Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · split_ifs with e e'
    · subst X
      subst j
      simp [UDual.schur]
    · subst X
      apply Finset.sum_eq_zero
      intro l _
      rw [UDual.schur, ite_eq_right (fun h => e' (h.1.trans h.2.symm))]
    · simp [UDual.schur_ne Y X e]
  · intro l _
    exact ((Y.coeff i j).continuous.mul (Complex.continuous_conj.comp
      (X.coeff l l).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem integral_poisson_entry (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X : UDual SU2) (i j : Fin X.dim) :
    ∫ u, (poisson r u : ℂ) * X.ρ u i j ∂haarProb SU2 =
      if i = j then (r : ℂ) ^ (X.dim - 1) / X.dim else 0 := by
  classical
  obtain ⟨k, hk⟩ := irrep_surjective X
  rw [integral_poisson_of_test hr (show Continuous (fun u => X.ρ u i j)
      from (X.coeff i j).continuous) k (if i = j then (X.dim : ℂ)⁻¹ else 0)]
  · have : X.dim - 1 = k := by simp [← hk]
    rw [this, mul_ite, mul_zero, div_eq_mul_inv]
  · intro n
    rw [← irrep_char, char_mul_entry]
    have he : X = irrep n ↔ n = k := by rw [← hk, irrep_injective.eq_iff, eq_comm]
    simp only [he]

end OAI.NumberTheory.Langlands.SU2
