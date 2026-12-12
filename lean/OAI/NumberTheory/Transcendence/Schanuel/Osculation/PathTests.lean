module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHol
public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Operators
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Path tests and logarithmic slopes

The type `PathTest` describes moving-endpoint tests and cube tests. The formal slope
`logSlope b` is the series for `log (1 + bX) / log (1 + X)`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open Matrix PowerSeries Curves.FormalHol

section
variable {K L : Type*} [Field K] [Field L]

def logLine (b : K) : K⟦X⟧ :=
  prim (C b * Ring.inverse (1 + C b * X))

lemma constant_logLine (b : K) : constantCoeff (logLine b) = 0 := constantCoeff_prim _

private lemma unitLine (b : K) : IsUnit (1 + C b * X) := by
  rw [isUnit_iff_constantCoeff]; simp

private lemma line0 (b : K) : constantCoeff (Ring.inverse (1 + C b * X)) = 1 := by
  simpa using congrArg constantCoeff (Ring.inverse_mul_cancel _ (unitLine b))

private lemma line1 (b : K) : coeff 1 (Ring.inverse (1 + C b * X)) = -b := by
  have h := congrArg (coeff 1) (Ring.inverse_mul_cancel _ (unitLine b))
  rw [coeff_one_mul,line0] at h
  simpa [eq_neg_iff_add_eq_zero] using h

lemma coeff_one_logLine (b : K) : coeff 1 (logLine b) = b := by
  rw [logLine, coeff_succ_prim _ 0]; simp [line0]

lemma coeff_two_logLine (b : K) : coeff 2 (logLine b) = b * (-b) / 2 := by
  rw [logLine, coeff_succ_prim _ 1, coeff_C_mul, line1]
  norm_num

lemma logLine_one_ne_zero : logLine (1:K) ≠ 0 := by
  intro h
  have g := coeff_one_logLine (1:K)
  rw [h,map_zero] at g
  exact zero_ne_one g

lemma map_logLine (f : K →+* L) (b : K) : PowerSeries.map f (logLine b) = logLine (f b) := by
  rw [logLine,map_prim,map_mul,map_C,logLine]
  congr 2
  apply (unitLine (f b)).mul_left_inj.mp
  rw [Ring.inverse_mul_cancel _ (unitLine _)]
  simpa using congrArg (PowerSeries.map f) (Ring.inverse_mul_cancel _ (unitLine b))

def logFactor (b : K) : K⟦X⟧ := mk fun i => coeff (i+1) (logLine b)

lemma constant_logFactor (b : K) : constantCoeff (logFactor b) = b := by
  rw [← coeff_zero_eq_constantCoeff_apply,logFactor,coeff_mk,coeff_one_logLine]

lemma coeff_one_logFactor (b : K) : coeff 1 (logFactor b) = b * (-b) / 2 := by
  rw [logFactor,coeff_mk]
  exact coeff_two_logLine _

lemma logLine_eq (b : K) : logLine b = X * logFactor b := by
  simpa [constant_logLine,logFactor] using sub_const_eq_X_mul_shift (logLine b)

lemma logFactor_one_unit : IsUnit (logFactor (1:K)) := by
  rw [isUnit_iff_constantCoeff,constant_logFactor]; exact isUnit_one

def logSlope (b : K) : K⟦X⟧ := logFactor b * Ring.inverse (logFactor 1)

lemma logSlope_mul_logFactor (b : K) : logSlope b * logFactor 1 = logFactor b := by
  rw [logSlope, mul_assoc,Ring.inverse_mul_cancel _ logFactor_one_unit,mul_one]

lemma logSlope_mul (b : K) : logSlope b * logLine 1 = logLine b := by
  rw [logLine_eq 1, mul_left_comm, logSlope_mul_logFactor, ← logLine_eq]

lemma constant_logSlope (b : K) : constantCoeff (logSlope b) = b := by
  simpa [constant_logFactor] using congrArg constantCoeff (logSlope_mul_logFactor b)

lemma coeff_one_logSlope (b : K) : coeff 1 (logSlope b) = (b - b^2) / 2 := by
  have h := congrArg (coeff 1) (logSlope_mul_logFactor b)
  rw [coeff_one_mul,constant_logFactor,mul_one,coeff_one_logFactor,constant_logSlope,coeff_one_logFactor] at h
  rw [← eq_sub_iff_add_eq] at h
  rw [h]
  ring

lemma map_logSlope (f : K →+* L) (b : K) : PowerSeries.map f (logSlope b) = logSlope (f b) := by
  apply mul_right_cancel₀ logLine_one_ne_zero
  rw [logSlope_mul]
  simpa [map_logLine] using congrArg (PowerSeries.map f) (logSlope_mul b)

lemma logSlope_zero : logSlope (0:K) = 0 := by
  apply mul_right_cancel₀ logLine_one_ne_zero
  rw [logSlope_mul,zero_mul,logLine,map_zero,zero_mul]
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim]

end

/-- Either eye (`eye = some a`) or cube test (`eye = none`). -/
structure PathTest (K : IntermediateField ℚ ℂ) (I α : Type*) (m : ℕ) where
  v : I → K⟦X⟧
  b : Fin (m+1) → K
  eye : Option α

namespace PathTest

variable {K : IntermediateField ℚ ℂ} {I α : Type*} {m : ℕ}

def input (s : PathTest K I α m) (u : Fin (m+1) → Bool) : I → K⟦X⟧ :=
  cubeInput s.v (logSlope ∘ s.b) u

lemma input_false (s : PathTest K I α m) : s.input (fun _ => false) = s.v := by
  simp [input, cubeInput]

variable [Fintype I]

def good (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ) : Prop :=
  ∀ a, s.eye = some a → s.b = 0 ∧ ∀ i, 0 < deg i → (H a *ᵥ s.v) i = 0

def accept (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (w : (Fin (m+1) → Bool) → I → ℂ⟦X⟧) : Prop :=
  match s.eye with
  | some a => ∀ i, m < deg i → ((H a).map Osculation.lift *ᵥ w (fun _ => false)) i = 0
  | none => ∑ u, cubeRow (logSlope ∘ s.b) u • w u = 0

def pass (s : PathTest K I α m) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (T : Operator K I) : Prop :=
  s.accept H deg (T ∘ s.input)

end PathTest

/-- Finite forcing on screens. -/
def FiniteTests {K : IntermediateField ℚ ℂ} {I α : Type*} [Fintype I] (m : ℕ)
    (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ) (e : I → K⟦X⟧)
    (target : (I → ℂ) → Prop) : Prop :=
  ∃ F : Finset (PathTest K I α m), (∀ s ∈ F, s.good H deg) ∧
    ∀ T : Operator K I, (∀ s ∈ F, s.pass H deg T) → target (constant (T e))

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
