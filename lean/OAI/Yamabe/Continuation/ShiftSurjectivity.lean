module

public import OAI.Yamabe.Continuation.ShiftedLaplacian
import OAI.Yamabe.Elliptic.LargeMass
import OAI.Yamabe.Elliptic.CovariantDerivative
import OAI.Yamabe.Elliptic.FirstOrderBasic
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Bundle

namespace OAI

/-!
# Surjectivity with large shift, for a smooth connection
-/

public section

namespace Yamabe.Continuation.ResolventProbe.ShiftedLaplacian

set_option maxSynthPendingDepth 8

open Manifolds Sobolev Elliptic
open scoped Yamabe.NormedInstances

/-- Parameter ellipticity. -/
private theorem symbol_condition
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Gram E} (hg : IsGram g) (ξ : E →L[ℝ] ℝ) (v : V) (a : ℝ)
    (ha : 0 ≤ a) (hor : 0 < a ∨ ξ ≠ 0)
    (hv : a • v = -(ξ (g.inverse ξ) • v)) :
    v = 0 := by
  have hp : 0 < a + ξ (g.inverse ξ) := by
    suffices h : 0 < a + g (g.inverse ξ) (g.inverse ξ) by
      rwa [hg.apply_inverse] at h
    rcases hor with ha | hξ
    · exact add_pos_of_pos_of_nonneg ha (hg.nonneg _)
    · refine add_pos_of_nonneg_of_pos ha (hg.pos fun he => hξ ?_)
      rw [← hg.apply_inverse ξ, he, map_zero]
  exact (smul_eq_zero.mp (show (a + ξ (g.inverse ξ)) • v = 0 by
    rw [add_smul, hv, neg_add_cancel])).resolve_left hp.ne'

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} {g : Riemannian X} {A : VectorConnection X V}

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_surjective (hP : P.Regular ⊤) (hg : g.SmoothMetric ⊤)
    (hA : P.SmoothConnection ⊤ A) (m : ℕ) [HighOrder m] :
    ∃ a : ℝ, 0 < a ∧ Function.Surjective (op P m g A a) := by
  have hQ := (regular_tangentBundle X).hom hP
  have h := firstOrder_covD hP hA
  have h' := (firstOrder_codiv hP hA hg).negative
  have hs := mass_surjective m h h' hP hQ
    (fun x ξ v a ha hor he => symbol_condition (hg.isGram x) ξ v a ha hor he)
  obtain ⟨a, ha, hs⟩ := ((Filter.eventually_gt_atTop 0).and hs).exists
  refine ⟨a, ha, fun f => ?_⟩
  obtain ⟨u, rfl⟩ := hs f
  refine ⟨u, HilbertSections.val_injective ?_⟩
  have hd : (sobolevOperator (m+1) P ((tangentBundle X).hom P) (P.covariantDerivative A) u).val = P.covariantDerivative A u.val :=
    funext (h.sobolevOperator_apply hP hQ u)
  rw [op_val hP hg hA.cSob]
  funext x
  rw [add_apply, smul_apply, ContinuousLinearMap.comp_apply]
  change _ = a • P.lower (m+2) m u x + _
  rw [Bundle.lower_apply hP (Nat.le_add_right ..), h'.sobolevOperator_apply hQ hP, hd]
  exact sub_eq_add_neg (a • u.val x) _

end Yamabe.Continuation.ResolventProbe.ShiftedLaplacian

end

end OAI
