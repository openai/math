module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Speed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SpeedShear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Dial speed via shear

*Arithmetic estimates* §E.6, explicit rotation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace MaxwellSpeed

open Matrix

lemma duplet (s : ℝ) :
    ∃ U V : Two, star U * U = 1 ∧ star V * V = 1 ∧
      !![1, 2 * Real.sinh s; 0, 1] * U = V * !![Real.exp s, 0; 0, Real.exp (-s)] := by
  let r := √(1 + Real.exp s ^ 2)
  have hr : 0 < r := by unfold r; positivity
  have q : r ^ 2 = 1 ^ 2 + Real.exp s ^ 2 := by
    rw [one_pow]
    exact Real.sq_sqrt (by positivity)
  refine ⟨_, _, turn_div hr q, turn_div hr (q.trans (add_comm ..)), ?_⟩
  simp [turn, Real.sinh_eq, Real.exp_neg]
  field_simp
  ring_nf
  trivial

lemma rates (s : ℝ) :
    Real.log (1 + ‖2 * Real.sinh s‖ ^ 2) ≤ (2 * min |s| √|s|) ^ 2 := by
  have c : Real.cosh (2*s) = 1 + 2 * Real.sinh s ^ 2 := by
    rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq s]
  calc
    _ ≤ Real.log (Real.cosh (2*s) ^ 2) := Real.log_le_log (by positivity) (by
      rw [Real.norm_eq_abs, sq_abs, c]; nlinarith [sq_nonneg (Real.sinh s ^ 2)])
    _ = 2 * Real.log (Real.cosh (2*s)) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by
      rcases le_total |s| √|s| with h | h
      · rw [min_eq_left h, mul_pow, sq_abs]
        have u := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq (2*s))
        rw [Real.log_exp] at u
        linarith
      · rw [min_eq_right h, mul_pow, Real.sq_sqrt (abs_nonneg s)]
        have c' : Real.cosh (2*s) ≤ Real.exp (2*|s|) := by
          rw [Real.cosh_eq]
          linarith only [Real.exp_le_exp.mpr (by gcongr; exact le_abs_self s : 2*s ≤ 2*|s|),
            Real.exp_le_exp.mpr (by linarith [neg_le_abs s] : -(2*s) ≤ 2*|s|)]
        linarith [(Real.log_le_log (Real.cosh_pos _) c').trans_eq (Real.log_exp _)]

variable [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts] [DialFacts] [DefectFacts] [TensorFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma RMaxwell_dist_dial {x : StateSpace A t ι} (hx : x.RMaxwell) (h : x.Localized)
      (s : ℝ) :
    dist x (x.dial s) ≤ 16 * t.width * √(Nat.card ι) * min |s| √|s| := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨U,V,hu,hv,e⟩ := duplet s
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 ((2 * Real.sinh s) • 1) 0 1
  have f : g * amp ι U = amp ι V * levels ι s (-s) := by
    simpa only [amp_mul, amp_rows, zero_smul, one_smul, g, levels, dialMatrix_eq] using
      congrArg (amp ι) e
  have nz := Rotor.nz (amp_rotate ι hv)
  have nn := Therm.width_nonneg t
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ dist ((x.dial s).tensor (x.dial (-s))) (x.tensor x) ^ 2 := by
      rw [sq_tensor, dist_comm x]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ = dist ((x.tensor x).act g) (x.tensor x) ^ 2 := by
      rw [← both, ← (isometry_act nz).dist_eq, ← push f nz (levels_det _ _),
        fix_amp hx hu, fix_amp hx hv]
    _ ≤ _ := RMaxwell_shear_act_upper hx h _
    _ ≤ Nat.card ι * t.width ^ 2 * (16 * min |s| √|s|) ^ 2 := by
      gcongr
      exact (rates s).trans (by gcongr; norm_num)
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end MaxwellSpeed

theorem MaxwellDialLaw.of_prerequisites [ActionFacts] [MaxwellFacts] [ComparatorFacts] [GradeFacts] [DialFacts] [DefectFacts] [TensorFacts] : MaxwellDialLaw where
  RMaxwell_D_dial := MaxwellSpeed.RMaxwell_D_dial
  RMaxwell_D_self := MaxwellSpeed.RMaxwell_D_self
  RMaxwell_dist_dial := MaxwellSpeed.RMaxwell_dist_dial
  RMaxwell_normalizedLow_self := MaxwellSpeed.RMaxwell_normalizedLow_self
  RMaxwell_normalizedHigh_self := MaxwellSpeed.RMaxwell_normalizedHigh_self
  RMaxwell_lowOut_dial := MaxwellSpeed.RMaxwell_lowOut_dial

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
