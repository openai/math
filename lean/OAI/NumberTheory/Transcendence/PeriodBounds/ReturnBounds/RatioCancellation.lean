module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ParameterRatios

/-! Cancellation. See ReturnBounds.Ratio. -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter _root_.Topology

public theorem Ratio.of_prerequisites : Ratio where
  absolute E L _ _ _ _ _ packet ρ C e hp := by
    rw [← Module.finrank_mul_finrank ℚ E L, Nat.cast_mul, mul_comm (Module.finrank ℚ E : ℝ),
      ← div_div, ← div_div packet]
    exact div_le_div_of_nonneg_right hp (by positivity)
  cancel K ρ C D e η h δ hK hr hcost hh hd := by
    generalize C * e * D = B at *
    calc
      _ ≤ K ^ (1 - η) * ρ / ((ρ / B) * K) :=
        div_le_div₀ (by positivity) hh (by positivity) (mul_le_mul_of_nonneg_right hd hK.le)
      _ = B / K ^ η := by
        rw [Real.rpow_sub hK, Real.rpow_one]
        field_simp
  tends r cost K C η h little := by
    have upper : Tendsto (fun n => C * cost n / K n ^ η) atTop (𝓝 0) := by
      simpa [← mul_div_assoc] using little.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds upper (h.mono fun _ z => z.1) (h.mono fun _ z => z.2)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
