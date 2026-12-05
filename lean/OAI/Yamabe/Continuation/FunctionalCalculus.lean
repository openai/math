module

public import OAI.Yamabe.Manifolds.Space.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach

namespace OAI

/-!
# Functional analytic lemmas for the resolvent
-/

public section

namespace Yamabe.Continuation.ResolventProbe.ShiftedLaplacian
open Function Manifolds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_homogeneous {f : E → F} (hf : SmoothAt ⊤ f 0)
    (hs : ∀ (a : ℝ) x, f (a • x) = a • f x) (x : E) :
    fderiv ℝ f 0 x = f x := by
  have hx : HasDerivAt (fun a : ℝ => a • x) x 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const x
  have hy : HasDerivAt (fun a : ℝ => a • f x) (f x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (f x)
  have hf' := (hf.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h := hf'.comp_hasDerivAt_of_eq 0 hx (zero_smul ..).symm
  simp only [Function.comp_def, hs] at h
  exact h.unique hy

variable [CompleteSpace E] [CompleteSpace F]

private theorem surjective_id_minus_compact (K : F →L[ℝ] F)
    (hK : IsCompactOperator K) (hi : Injective ⇑(1 - K)) :
    Surjective ⇑(1 - K) := by
  rcases hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ)) with he | hr
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have h : K x = x := (hx.apply_eq_smul).trans (one_smul ..)
    exact False.elim (hx.2 (hi (by simp [h])))
  · rw [spectrum.mem_resolventSet_iff, map_one,
      ContinuousLinearMap.isUnit_iff_bijective] at hr
    exact hr.2

private theorem invertible {L : E →L[ℝ] F} (h : Bijective L) : L.IsInvertible :=
  ⟨.ofBijective L (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2), rfl⟩

/-- Injectivity plus compact perturbation of an isomorphism. -/
theorem invertible_of_compact_diff
    {L M : E →L[ℝ] F} (hi : Injective L) (hM : Bijective M)
    (h : IsCompactOperator ⇑(M - L)) :
    L.IsInvertible := by
  obtain ⟨m, rfl⟩ := invertible hM
  have hs := surjective_id_minus_compact
    ((m.toContinuousLinearMap - L) ∘L m.symm.toContinuousLinearMap)
    (h.comp_clm m.symm.toContinuousLinearMap)
  have heq : 1 - (m.toContinuousLinearMap - L) ∘L m.symm.toContinuousLinearMap =
      L ∘L m.symm.toContinuousLinearMap := by
    ext x
    simp
  rw [heq] at hs
  refine invertible ⟨hi, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hs (hi.comp m.symm.injective) y
  exact ⟨m.symm x, hx⟩

end Yamabe.Continuation.ResolventProbe.ShiftedLaplacian

end

end OAI
