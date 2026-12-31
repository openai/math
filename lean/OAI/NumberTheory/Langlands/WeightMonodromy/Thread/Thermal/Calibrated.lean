module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Calibrated input

A thermal with matching nonarchimedean norm and scale inverse depth.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

variable {K : Type} [NormedField K] {T : Thermal K}

structure Calibrated (T : Thermal K) : Prop where
  abs (i : Index) (w : T.Sample i) (x : K) : (T.τ i w).abs x = ‖x‖
  scale (i : Index) (w : T.Sample i) : (T.τ i w).scale = i.b⁻¹

lemma Calibrated.charge_le (c : T.Calibrated) {x : K} {d : ℝ}
    (h : ‖x‖ ≤ Real.exp d) (i : Index) (w : T.Sample i) :
    (T.τ i w).charge x ≤ ↑(d/i.b) := by
  rw [Tensor.Tariff.charge_le_iff, c.abs, Tensor.Tariff.size, c.scale]
  rw [Tensor.mass, inv_inv, ← WithBot.coe_mul, mul_div_cancel₀ _ i.b_pos.ne']
  exact h

lemma Calibrated.nonarch (c : T.Calibrated) : IsNonarchimedean (norm : K → ℝ) := by
  obtain ⟨i⟩ := Filter.nonempty_of_neBot omega.f
  obtain ⟨w⟩ : Nonempty (T.Sample i) := inferInstance
  rw [← funext (c.abs i w)]
  exact Tensor.Tariff.isNonarchimedean _ (T.side i w)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
