module

public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.Gram.Trace
import Mathlib.Analysis.InnerProductSpace.Dual

namespace OAI

/-! The solder frame as an `IsGramFrame`. -/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

open Set Filter Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}

namespace Solder

variable (θ : Solder X (Rn d)) {x : X} (hx : (θ x).IsInvertible)
include hx

lemma finrank : Module.finrank ℝ (TangentFiber X) = d :=
  hx.choose.toLinearEquiv.finrank_eq.trans Rn.finrank

lemma isGramFrame : IsGramFrame (θ.metric x) (θ.frame x) :=
  (IsGramIso.of_pull (Gram.std _) hx).frame (Rn.basis d)

variable [FiniteDimensional ℝ E]

lemma norm_sharp (ℓ : TangentFiber X →L[ℝ] ℝ) :
    ‖θ x ((θ.metric x).inverse ℓ)‖ = ‖ℓ ∘L (θ x).inverse‖ := by
  have hg := (θ.isGramFrame hx).isGram
  let v := (θ.metric x).inverse ℓ
  have h : Gram.std _ (θ x v) = ℓ ∘L (θ x).inverse := by
    ext y
    obtain ⟨u, rfl⟩ := hx.surjective y
    rw [ContinuousLinearMap.comp_apply, hx.inverse_apply_self]
    change θ.metric x ((θ.metric x).inverse ℓ) u = _
    rw [hg.apply_inverse]
  rw [← h]
  exact ((InnerProductSpace.toDualMap ℝ (Rn d)).norm_map (θ x v)).symm

lemma length_dual (ℓ : TangentFiber X →L[ℝ] ℝ) :
    (θ.metric x).dual.length ℓ = ‖ℓ ∘L (θ x).inverse‖ := by
  rw [← θ.norm_sharp hx, ← Gram.length_std]
  exact (θ.isGramFrame hx).isGram.iso_flat.inverse.length_map ℓ |>.symm

end Solder
end Yamabe.Manifolds

end

end

end OAI
