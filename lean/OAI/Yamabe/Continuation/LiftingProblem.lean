module

public import OAI.Yamabe.Continuation.RegularLayers
public import OAI.Yamabe.Cohomology.AlexanderSpanier

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.LayerFamily
open Yamabe.Cohomology.AlexanderSpanier

variable {I : Type} (S : LayerFamily I)

structure Comparison : Prop where
  regular_equations : ∀ k, (S.layer k).RegularEquation
  properFamily : ∀ s, S.ProperFamily s
  index : (S.layer 0).d = 0
  acyclic : ∀ k : ℕ, k ≠ 0 → 0 ≤ (S.layer k).index →
    (cochainComplex (S.layer k).Configuration).Vanishes (S.layer k).index
  start : ∀ k, k ≠ 0 → (S.layer k).roots 0 = ∅
  finish : ∀ k, (S.layer k).roots 1 = ∅

end Yamabe.Continuation.LayerFamily

-- Output: Yamabe.Continuation.LayerFamily.Comparison.count_eq_zero {S : LayerFamily I} (h : S.Comparison) :
--   (S.layer 0).count = 0

end

end

end OAI
