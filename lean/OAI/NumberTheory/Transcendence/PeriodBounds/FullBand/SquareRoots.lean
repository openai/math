module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale
public import Mathlib.Analysis.Real.Sqrt
import OAI.Analysis.NegligibleDistance

/-!
# Square root in trimmed units

Reading distances themselves when squared distances may be unlimited.
`rooted` is used on legal heights only (image of trim).
e.g. see also OAI.NumberTheory.Transcendence.Schanuel.Pad.Faint on vanishing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter

variable {α : Type*} {U : Ultrafilter α}

/-- Square root on legal heights. Not field square root --- we are
on real sequences modulo o(1) here, taking ordinary square root
(before trimming). -/
def rooted (x : Ht U) : Ht U :=
  trim U fun i => √(Function.invFun (trim U) x i)

lemma trim_sqrt_mono {f g} (h : trim U f ≤ trim U g) :
    trim U (fun i => √(f i)) ≤ trim U (fun i => √(g i)) := by
  refine trim_le_iff.mpr fun ε hε => (trim_le_iff.mp h (ε^2) (by positivity)).mono fun i hi => ?_
  rw [Real.sqrt_lt' (by positivity)]
  rw [add_sq, Real.sq_sqrt']
  exact hi.trans_le (add_le_add_left (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) _)

lemma rooted_trim (f) :
    rooted (trim U f) = trim U (fun i => √(f i)) := by
  have e := Function.invFun_eq (f := trim U) (show ∃ g, trim U g = trim U f from ⟨_,rfl⟩)
  exact le_antisymm (trim_sqrt_mono e.le) (trim_sqrt_mono e.ge)

lemma rooted_real (x : ℝ) :
    rooted (algebraMap ℝ (Ht U) x) = algebraMap ℝ _ √x := by
  rw [← trim_const, rooted_trim, trim_const]

lemma rooted_zero : rooted (0 : Ht U) = 0 := by simpa using rooted_real (U := U) 0

lemma rooted_mono : MonotoneOn rooted (Set.range (trim U)) := by
  rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ h
  rw [rooted_trim, rooted_trim]; exact trim_sqrt_mono h

lemma rooted_sq (s : Scale α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    rooted (s.eval fun i => f i ^ 2) = trim s.U (fun i => √(s.weight i) * f i) := by
  rw [OAI.Analysis.Scale.eval, rooted_trim]
  simp only [Real.sqrt_mul (s.nonneg _), Real.sqrt_sq (hf _)]

lemma rooted_sq_zero (s : Scale α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    rooted (s.eval fun i => f i ^ 2) = 0 ↔ s.eval (fun i => f i ^ 2) = 0 := by
  rw [rooted_sq s hf, trim_eq_zero_iff]
  exact OAI.Analysis.Scale.negligible_iff.symm

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
