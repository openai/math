module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CountGood
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration

/-! Good-primes finiteness; closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

public theorem finite_dual_with_bounds {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (b : Wave.Probe) (C : ℝ) :
    ∃ _ : HaveStabilizers, {ρ : UDual T.K | (ρ.dim : ℝ) ≤ C ∧ b.cost ρ ≤ C ∧
      ∀ p : Nat.Primes, C < p.val → ρ.urep.lieQuotient.Good p}.Finite := by
  let := haveWave
  let := HaveRestoration.proved
  exact ⟨inferInstance, T.finite_cost_good b C⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
