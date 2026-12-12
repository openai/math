module

public import OAI.NumberTheory.Transcendence.MixedTate.NormSpec
public import OAI.NumberTheory.Transcendence.MixedTate.OneVelocity
public import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.Groups.Velocity.Pure
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

/-- The Euler derivation kills all normalized periods, not the Tate period. -/
public theorem NormalizedTheorem.assemblyStep [RealizationTheory] [OneKummerTheory]
    (h : OneGeneric) : NormalizedTheorem := by
  intro ρ hρ alg
  unfold OneGeneric at h
  obtain ⟨D,d⟩ := h.velocity_weight
  have dt : D tatePeriod = -2 * tatePeriod := by
    simpa [hTate_P_apply] using hTate_tateAction.pureWeight.euler
      (h.exhausts isOneMotivic_tate) (d isOneMotivic_tate) () ()
  have ne : ρ ≠ 0 := fun e => tatePeriod_ne_zero (by rw [← hρ,e]; simp)
  have dr : D ρ = -ρ := by
    apply mul_left_cancel₀ ne
    rw [← hρ, sq, D.leibniz, smul_eq_mul] at dt
    linear_combination dt/2
  have le : normalizedField ρ ≤ D.constField := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨A,n,X,hx,i,j,rfl⟩
    show D _ = 0
    rw [D.leibniz_div, dr, hx.pureWeight.euler
      (h.exhausts hx.isOneMotivic) (d hx.isOneMotivic)]
    push_cast
    ring
  have : D tatePeriod = 0 := FieldDerivation.deriv_zero_of_isAlgebraic
    (D.over (K := normalizedField ρ) (fun x => le x.prop)) alg
  exact mul_ne_zero (by norm_num) tatePeriod_ne_zero (dt.symm.trans this)

end OAI.NumberTheory.Transcendence.MixedTate
