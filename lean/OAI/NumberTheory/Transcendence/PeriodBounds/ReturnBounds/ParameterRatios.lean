module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cancellation of the packet parameter

*Arithmetic estimates* §2, also applies in *p-adic Schanuel* §6, putting C the reciprocal
of the packet constant.

This builds on the proof of the return bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter _root_.Topology

structure Ratio : Prop where
  absolute (E L : Type) [Field E] [Field L] [Algebra E L]
    [NumberField E] [NumberField L] (packet ρ C e : ℝ)
    (hp : ρ / (C * e) ≤ packet / Module.finrank E L) :
    ρ / (C * e * Module.finrank ℚ E) ≤ packet / Module.finrank ℚ L
  cancel (K ρ C D e η h δ : ℝ) (hK : 0 < K) (hr : 0 < ρ) (hcost : 0 < C * e * D)
    (hh : 1 + h ≤ K ^ (1 - η) * ρ)
    (hd : ρ / (C * e * D) ≤ δ) :
    (1 + h) / (δ * K) ≤ C * e * D / K ^ η
  tends (r cost K : ℕ → ℝ) (C η : ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ C * cost n / K n ^ η)
    (little : Tendsto (fun n => cost n / K n ^ η) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
