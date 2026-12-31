module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.ExplicitArchDefs
import OAI.NumberTheory.Langlands.MerLogDeriv
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Logarithmic derivative of completion
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands

namespace MerUnits

lemma logDeriv_ofShifts {s : ℂ} {A : Multiset ℂ}
    (h : ofShifts A s ≠ 0) :
    logDeriv (ofShifts A) s = (A.map (fun μ ↦ digammaℝ (s+μ))).sum := by
  induction A using Multiset.induction_on with
  | empty =>
    simp [logDeriv_apply, show ((1:MerUnits) : ℂ → ℂ) = fun _ ↦ 1 from rfl]
  | @cons μ A ih =>
    rw [ofShifts_apply, Multiset.map_cons, Multiset.prod_cons,
      ← ofShifts_apply A, ← Gammaℝ_apply, ← translate_apply] at h
    have ha := left_ne_zero_of_mul h
    have hb := right_ne_zero_of_mul h
    rw [ofShifts_cons, MerUnits.logDeriv_mul ha hb, logDeriv_translate, ih hb,
      funext Gammaℝ_apply, Multiset.map_cons, Multiset.sum_cons]
    rfl

lemma logDeriv_expLinear (a s : ℂ) :
    logDeriv (expLinear a) s = a := by
  rw [funext (expLinear_apply a), logDeriv_apply,
    ((hasDerivAt_id' s).const_mul a).cexp.deriv]
  field_simp

end MerUnits

namespace EulerData

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {s : ℂ}

lemma logDeriv_archFactor (h : D.archFactor s ≠ 0) :
    logDeriv D.archFactor s = (D.shifts.map (fun μ ↦ digammaℝ (s+μ))).sum :=
  MerUnits.logDeriv_ofShifts h

lemma logDeriv_conductorFactor (D : EulerData K) (s : ℂ) :
    logDeriv D.conductorFactor s = Real.log D.conductor / 2 :=
  MerUnits.logDeriv_expLinear ..

lemma logDeriv_completed (ha : D.archFactor s ≠ 0) (hl : D.L s ≠ 0) :
    logDeriv D.completed s =
      Real.log D.conductor / 2 + (D.shifts.map (fun μ ↦ digammaℝ (s+μ))).sum +
        logDeriv D.L s := by
  have hc := D.conductorFactor_ne_zero s
  have hn : (D.conductorFactor * D.archFactor : MerUnits) s ≠ 0 :=
    (MerUnits.mul_apply_left hc D.archFactor).trans_ne (mul_ne_zero hc ha)
  rw [completed, MerUnits.logDeriv_mul hn hl, MerUnits.logDeriv_mul hc ha,
    logDeriv_archFactor ha, logDeriv_conductorFactor]

lemma HasFE.logDeriv_eq {ε : ℂˣ} (h : D.HasFE ε) (s : ℂ) :
    logDeriv D.completed s = -conj (logDeriv D.completed (1 - conj s)) := by
  conv_lhs => rw [h.eq_mer]
  rw [MerUnits.logDeriv_const_mul, MerUnits.logDeriv_conjugate,
    MerUnits.logDeriv_reflect, map_neg]

end EulerData
end OAI.NumberTheory.Langlands
