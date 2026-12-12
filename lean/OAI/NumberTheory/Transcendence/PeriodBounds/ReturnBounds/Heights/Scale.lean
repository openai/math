module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ScaleArithmetic

/-!
# Scale and size conventions

This builds on the proof of the return bounds.
Includes adaptation (diagonal) from
`OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Directional.Proof`
(short private argument; here specifying nonnegativity of sequence).
Analogues for coefficient max include Mathlib's
`Polynomial.supNorm` and the integer-coefficient case
`mvHeight` of `CurvePeriods.Approx.Defs`; finite range as in
`Arith.finiteRange_mvCoeff`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open MvPolynomial Real Filter

section Coeff
variable {σ R : Type} [NormedCommRing R]

/-- Archimedean coefficient max when over ℤ or ℂ. -/
def coeffMax (P : MvPolynomial σ R) : ℝ :=
  ⨆ m, ‖P.coeff m‖

theorem coeffMax_spec (P : MvPolynomial σ R) :
    IsGreatest (Set.range fun m => ‖P.coeff m‖) (coeffMax P) := by
  have h : (Set.range P.coeff).Finite := (AddMonoidAlgebra.coeff P).finite_range
  have h' : (Set.range (norm ∘ P.coeff)).Finite := by
    rw [Set.range_comp]; exact h.image norm
  exact h'.isCompact.isGreatest_sSup (Set.range_nonempty _)

theorem le_coeffMax (P : MvPolynomial σ R) (m) : ‖P.coeff m‖ ≤ coeffMax P :=
  (coeffMax_spec P).2 (Set.mem_range_self m)

theorem coeffMax_le {P : MvPolynomial σ R} {x : ℝ} :
    coeffMax P ≤ x ↔ ∀ m, ‖P.coeff m‖ ≤ x := by
  refine ⟨fun h m => (le_coeffMax P m).trans h, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (coeffMax_spec P).1
  exact hm ▸ h m

theorem coeffMax_zero : coeffMax (0 : MvPolynomial σ R) = 0 := by
  simp [coeffMax]

theorem coeffMax_pos {P : MvPolynomial σ R} (hP : P ≠ 0) : 0 < coeffMax P := by
  by_contra! h
  have h' := coeffMax_le.mp h
  simp only [norm_le_zero_iff] at h'
  exact hP (MvPolynomial.ext _ _ fun m => by simp [h'])

variable {P : MvPolynomial σ ℤ} {B : ℝ}

theorem coeffBound_iff_log (hP : P ≠ 0) :
    CoeffBound B P ↔ log (coeffMax P) ≤ B := by
  rw [log_le_iff_le_exp (coeffMax_pos hP), coeffMax_le]
  rfl

theorem one_le_coeffMax (hP : P ≠ 0) : 1 ≤ coeffMax P := by
  obtain ⟨m, hm⟩ := (coeffMax_spec P).1
  dsimp only at hm
  have ht : P.coeff m ≠ 0 := norm_pos_iff.mp (hm.symm ▸ coeffMax_pos hP)
  rw [← hm, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ht

theorem coeff_log_nonneg (Q : MvPolynomial σ ℤ) : 0 ≤ log (coeffMax Q) := by
  by_cases h : Q = 0
  · simp [h, coeffMax_zero]
  · exact log_nonneg (one_le_coeffMax h)

/-- Degree + log coefficient norm (at zero we take this as zero). -/
def weight (Q : MvPolynomial σ ℤ) : ℝ := Q.totalDegree + log (coeffMax Q)

theorem degree_le_weight (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ weight Q :=
  le_add_of_nonneg_right (coeff_log_nonneg Q)

theorem weight_nonneg (Q : MvPolynomial σ ℤ) : 0 ≤ weight Q :=
  (Nat.cast_nonneg _).trans (degree_le_weight Q)

theorem sizeBound_iff : SizeBound B P ↔ weight P ≤ B := by
  by_cases h : P = 0
  · simp [h, SizeBound, CoeffBound, (exp_pos _).le, weight, coeffMax_zero]
  rw [SizeBound, coeffBound_iff_log h, le_sub_iff_add_le', weight]
  exact and_iff_right_of_imp ((degree_le_weight P).trans ·)

end Coeff

section Scales

variable {s : Stage} {V : Type*} [Norm V] {f : ℕ → V}

-- Modified from diagonal in OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Directional.Proof
private theorem diagonal_pos (P : ℝ → ℕ → Prop)
    (h : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop, P r m) :
    ∃ r : ℕ → ℝ, (∀ i, 0 ≤ r i) ∧ Tendsto r atTop (nhds 0) ∧ ∀ᶠ m in atTop, P (r m) m := by
  classical
  let Q (m j : ℕ) := P (1 / (j + 1)) m
  let g m := Nat.findGreatest (Q m) m
  have a j : ∀ᶠ m in atTop, Q m j := h _ (by positivity)
  have b : Tendsto g atTop atTop :=
    tendsto_atTop.2 fun j => ((a j).and (eventually_ge_atTop j)).mono fun _ w =>
      Nat.le_findGreatest w.2 w.1
  refine ⟨fun i => 1 / (g i + 1), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp b, ?_⟩
  exact (a 0).mono fun m k => (show Q m (g m) from Nat.findGreatest_spec (Nat.zero_le _) k)

theorem little_iff :
    s.Little f ↔ ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ‖f n‖ ≤ s.k n ^ δ n := by
  constructor
  · exact diagonal_pos _
  · rintro ⟨δ, -, h, h'⟩ t ht
    filter_upwards [h', h.eventually (ge_mem_nhds ht)] with n h₁ h₂
    exact h₁.trans (rpow_le_rpow_of_exponent_le (s.one_lt n).le h₂)

theorem faint_iff :
    s.Faint f ↔ ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ‖f n‖ ≤ exp (-(s.k n ^ (1 - δ n))) := by
  constructor
  · intro h
    apply diagonal_pos (fun d n => ‖f n‖ ≤ exp (-(s.k n ^ (1 - d))))
    intro d hd
    exact (h.lt (sub_lt_self 1 hd)).mono fun _ h₁ => h₁.le
  · rintro ⟨δ, -, h, h'⟩ t ht
    filter_upwards [h', h.eventually (ge_mem_nhds (sub_pos.mpr ht.2))] with n h₁ h₂
    exact h₁.trans (exp_le_exp.mpr (neg_le_neg (rpow_le_rpow_of_exponent_le
      (s.one_lt n).le (le_sub_comm.mp h₂))))

theorem little_weight_iff {σ : Type} (P : ℕ → MvPolynomial σ ℤ) :
    s.Little (fun n => weight (P n)) ↔
      s.Little (fun n => ((P n).totalDegree : ℝ)) ∧
      s.Little (fun n => log (coeffMax (P n))) := by
  refine ⟨fun h => ⟨h.of_le ?_, h.of_le ?_⟩, fun h => h.1.add h.2⟩
  · exact Eventually.of_forall fun n =>
      (Real.norm_of_nonneg (Nat.cast_nonneg _)).trans_le (degree_le_weight _)
  · exact Eventually.of_forall fun n =>
      (Real.norm_of_nonneg (coeff_log_nonneg _)).trans_le
        (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Scales

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
