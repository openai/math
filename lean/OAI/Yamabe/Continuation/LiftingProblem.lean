module

public import OAI.Yamabe.Continuation.RegularLayers
public import OAI.Yamabe.Cohomology.AlexanderSpanier

/-!
The comparison hypotheses include compactness, relative cohomology vanishing and emptiness of the
higher layers at both endpoints.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.LayerFamily
open Yamabe.Cohomology.AlexanderSpanier

variable {I : Type} (S : LayerFamily I)

/-- Each layer gives a regular gauge problem. The solution families are proper.
At higher layers with nonnegative index, rational Alexander–Spanier cohomology
of the configuration quotient vanishes in the degree given by the index. -/
structure Comparison : Prop where
  regular_equations : ∀ k, (S.layer k).RegularEquation
  properFamily : ∀ s, S.ProperFamily s
  index : (S.layer 0).d = 0
  acyclic : ∀ k : ℕ, k ≠ 0 → 0 ≤ (S.layer k).index →
    (cochainComplex (S.layer k).Configuration).Vanishes (S.layer k).index
  start : ∀ k, k ≠ 0 → (S.layer k).roots 0 = ∅
  finish : ∀ k, k ≠ 0 → (S.layer k).roots 1 = ∅

end Yamabe.Continuation.LayerFamily

end

end

end OAI
