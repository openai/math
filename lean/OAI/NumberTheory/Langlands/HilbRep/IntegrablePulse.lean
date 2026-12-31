module

public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw

/-! # P3 Laplace tests: actual integrated operator on the Hilbert space -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Analysis.Langlands

open _root_.MeasureTheory Complex

variable (V : HilbRep (Multiplicative ℝ)) (h : ℝ → ℂ)

/-- The integral exists vectorwise. -/
def Admits : Prop :=
  ∀ v, Integrable (fun x => pulse h x • V.ρ (.ofAdd x) v)

variable {V h}

theorem admits_compact (hh : Continuous h) (hc : HasCompactSupport h) : V.Admits h :=
  V.integrable_integrate hh hc

theorem Admits.apply (ha : V.Admits h) (v : V) :
    V.integrate h v = ∫ x, pulse h x • V.ρ (.ofAdd x) v :=
  pointInt_apply (T := fun x => pulse h x • V.ρ (.ofAdd x)) ha v

private lemma pair (s : ℂ) (x : ℝ) :
    pulse h x * timeExp s (.ofAdd x) = exp ((s - 1/2) * x) * h x := by
  change (h x * _) * exp (s * x) = _
  rw [ofReal_exp, mul_assoc, ← exp_add,
    show ((-x / 2 : ℝ) : ℂ) + s * x = (s - 1/2) * x by push_cast; ring, mul_comm]

theorem Admits.eigen (ha : V.Admits h) {s : ℂ} {v : V} (hv : v ∈ V.exponent s) :
    V.integrate h v = laplace h (s - 1/2) • v := by
  rw [ha.apply, laplace, ← integral_smul_const]
  simp_rw [V.mem_exponent.mp hv, smul_smul, pair, smul_eq_mul]

theorem HasWeight.admits {w : ℝ} (hw : V.HasWeight w)
    (hl : Integrable (fun x : ℝ => exp ((w - 1/2) * x) * h x)) :
    V.Admits h := by
  intro v
  have k : Continuous fun x : ℝ =>
      (timeExp (w : ℂ) (.ofAdd x))⁻¹ • V.ρ (.ofAdd x) v :=
    (Continuous.inv₀ (by fun_prop) (fun _ => exp_ne_zero _)).smul
      ((V.continuous_ρ v).comp (by fun_prop))
  simp_rw [← pair] at hl
  apply (hl.norm.mul_const ‖v‖).mono'
  · have := hl.aestronglyMeasurable.smul k.aestronglyMeasurable
    apply this.congr
    filter_upwards with x
    change (pulse h x * (_ : ℂ)) • (_ : ℂ) • (_ : V) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀, mul_one]
    exact exp_ne_zero _
  · filter_upwards with x
    rw [norm_smul, hw, norm_mul,
      show ‖timeExp _ (.ofAdd x)‖ = Real.exp (w * x) from ?_, mul_assoc]
    · rfl
    · change ‖exp _‖ = _
      simp [norm_exp]

theorem weight_of_lines {w : ℝ} (p : V.PureSpectrum w) : V.HasWeight w := by
  intro x v
  have l := p.sum.hasSum_linearIsometryEquiv_symm (p.sum.linearIsometryEquiv v)
  rw [LinearIsometryEquiv.symm_apply_apply] at l
  refine (isClosed_eq ((V.ρ x).continuous.norm)
    (continuous_const.mul continuous_norm)).mem_of_tendsto l ?_
  let c := p.sum.linearIsometryEquiv v
  let z (t : ℝ) := timeExp (w + I * t) x
  have zn (t) : ‖z t‖ = Real.exp (w * x.toAdd) := by
    change ‖exp ((w + I * t) * _)‖ = _
    simp [norm_exp]
  refine Filter.Eventually.of_forall ?_
  intro s
  change ‖V.ρ x (∑ t ∈ s, (V.lineSpace w t).subtypeₗᵢ (c t))‖ = _ * _
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [map_sum]
  have key (t) : V.ρ x ((V.lineSpace w t).subtypeₗᵢ (c t)) =
      (V.lineSpace w t).subtypeₗᵢ (z t • c t) :=
    V.mem_exponent.mp (c t).property x
  simp_rw [key]
  rw [mul_pow, p.sum.OrthogonalFamily.norm_sum, p.sum.OrthogonalFamily.norm_sum]
  simp only [norm_smul, zn, mul_pow, Finset.mul_sum, c]

private theorem expand_cell (f : ℝ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ u : ℝ, ∀ s : Finset ℝ, (∀ t ∈ s, u ≤ t ∧ t < u + 1) →
      ∑ t ∈ s, f t ≤ C * Real.log (2 + |u|))
    (u : ℝ) (s : Finset ℝ) (hs : ∀ t ∈ s, |t - u| ≤ 1) :
    ∑ t ∈ s, f t ≤ 6 * C * Real.log (2 + |u|) := by
  have k (a) (ha : |a - u| ≤ 1) (s : Finset ℝ) (hs : ∀ t ∈ s, a ≤ t ∧ t < a + 1) :
      ∑ t ∈ s, f t ≤ C * (2 * Real.log (2 + |u|)) := by
    refine (h a s hs).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [← Real.log_rpow (by positivity), Real.rpow_two]
    apply Real.log_le_log (by positivity)
    have : |a| ≤ 1 + |u| := (abs_sub_abs_le_abs_sub a u).trans ha |> sub_le_iff_le_add.mp
    nlinarith [abs_nonneg u]
  rw [← s.sum_filter_add_sum_filter_not (fun t => t < u),
    ← (s.filter (fun t => ¬ t < u)).sum_filter_add_sum_filter_not (fun t => t < u + 1)]
  refine le_trans (add_le_add (k (u-1) ?_ _ ?_) (add_le_add (k u ?_ _ ?_) (k (u+1) ?_ _ ?_))) ?_
  all_goals
    simp only [Finset.mem_filter, abs_le] at *
    grind

/-- One-grade hypotheses, using the unit half-open counting estimate as in P3. -/
theorem spectrum_of_unit_count (w : ℝ)
    (sum : IsHilbertSum ℂ _ fun t => (V.lineSpace w t).subtypeₗᵢ)
    (finite : ∀ t, FiniteDimensional ℂ (V.lineSpace w t))
    (C : ℝ) (hc : 0 ≤ C)
    (count : ∀ u : ℝ, ∀ s : Finset ℝ, (∀ t ∈ s, u ≤ t ∧ t < u + 1) →
      ∑ t ∈ s, (V.lineDim w t : ℝ) ≤ C * Real.log (2 + |u|)) :
    V.PureSpectrum w :=
  ⟨sum,finite,6*C,expand_cell _ C hc count⟩

end OAI.NumberTheory.Langlands.HilbRep
