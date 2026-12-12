module

public import OAI.NumberTheory.Transcendence.TensorRate.Dilation

/-!
# Lower dilation

Analogue at zero; for the prose before "Operations on a list of columns".
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical
open Filter Topology

def LowerDilation : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist →
    ∃ q : Rates K E,
      q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, q x ≤ p x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) (𝓝[>] 0) (𝓝 (q x))) ∧
      (IsModRates p → IsModRates q)

end OAI.NumberTheory.Transcendence.TensorRate
