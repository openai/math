module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic

/-! Further backing for `Exact`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

def ExactProfile : Prop :=
  ∀ {K : Type} [Field K] (H : Obj K Plane → ℝ),
    Exact H ↔ ∃ p : Rates K Plane, p.d = dist ∧
      ConeRates (p : Obj K Plane → ℝ) ∧
      ∀ x, p x * Real.log 2 = H x

end OAI.NumberTheory.Transcendence.TensorRate
