module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Topology on real continuous linear equivalences

We view a continuous linear equivalence as specified by its linear coefficients in both
directions. This file adds the corresponding topology instance in the category of normed
spaces. We make no completeness assumption.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Yamabe.Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def clePair (e : E ≃L[ℝ] F) : (E →L[ℝ] F) × (F →L[ℝ] E) := (e, e.symm)

instance : TopologicalSpace (E ≃L[ℝ] F) :=
  TopologicalSpace.induced clePair inferInstance

theorem isEmbedding_clePair : IsEmbedding (clePair (E := E) (F := F)) where
  eq_induced := rfl
  injective := by
    intro e f h
    ext v
    exact congrArg (fun p => p.1 v) h

instance : TopologicalSpace.MetrizableSpace (E ≃L[ℝ] F) :=
  isEmbedding_clePair.metrizableSpace

instance [SecondCountableTopology (E →L[ℝ] F)] [SecondCountableTopology (F →L[ℝ] E)] :
    SecondCountableTopology (E ≃L[ℝ] F) :=
  isEmbedding_clePair.secondCountableTopology

theorem continuous_clePair : Continuous (clePair (E := E) (F := F)) :=
  isEmbedding_clePair.continuous

theorem continuous_cle_coe : Continuous (fun e : E ≃L[ℝ] F => (e : E →L[ℝ] F)) :=
  continuous_clePair.fst

theorem continuous_cle_symm : Continuous (fun e : E ≃L[ℝ] F => e.symm) :=
  isEmbedding_clePair.isInducing.continuous_iff.mpr
    (continuous_clePair.snd.prodMk continuous_clePair.fst)

end Yamabe.Manifolds

end

end

end OAI
