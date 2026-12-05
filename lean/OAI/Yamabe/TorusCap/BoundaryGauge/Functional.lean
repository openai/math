module
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Complemented

namespace OAI

/-!
# Functional analytic steps for boundary action and slice
-/

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

section Perturb

open Function

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem split {A : E →L[ℝ] F} (h : Surjective A) :
    ∃ s : F →L[ℝ] E, ∀ x, A (s x) = x := by
  let : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  let e := A.equivProdOfSurjectiveOfIsCompl A.ker.orthogonalProjectionOnto
    (LinearMap.range_eq_top.mpr h) (LinearMap.range_eq_top.mpr fun v =>
      ⟨v, A.ker.orthogonalProjectionOnto_mem_subspace_eq_self v⟩)
    (by rw [Submodule.ker_orthogonalProjectionOnto]; exact A.ker.isCompl_orthogonal)
  exact ⟨e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ F _, fun x =>
    congrArg Prod.fst (e.apply_symm_apply (x, 0))⟩

/-- Surjectivity persists under compact perturbation provided the kernel
of the new operator sits inside the kernel of the old one. -/
theorem surjective_perturb {A B : E →L[ℝ] F} (h : Surjective A)
    (hc : IsCompactOperator ⇑(A-B)) (hk : ∀ x, B x = 0 → A x = 0) :
    Surjective B := by
  obtain ⟨s, hs⟩ := split h
  let T := (A-B) ∘L s
  have hT x : T x = x - B (s x) := by
    rw [show T x = A (s x) - B (s x) from rfl, hs]
  have hc' : IsCompactOperator T := hc.comp_clm s
  rcases hc'.hasEigenvalue_or_mem_resolventSet one_ne_zero with he|he
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hx' : T x = x := hx.apply_eq_smul.trans (one_smul _ _)
    rw [hT, sub_eq_self] at hx'
    exact (hx.2 ((hs x).symm.trans (hk _ hx'))).elim
  · change IsUnit (algebraMap ℝ _ 1 - T) at he
    rw [map_one] at he
    obtain ⟨R, hR⟩ := he.exists_right_inv
    intro x
    have : R x - T (R x) = x := DFunLike.congr_fun hR x
    rw [hT, sub_sub_cancel] at this
    exact ⟨s (R x), this⟩

end Perturb

/-- If f is differentiable through a compact linking map, the derivative is compact. -/
theorem compact_fderiv {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → H} (L : F →L[ℝ] G) (g : E → F) (M : G →L[ℝ] H) {x : E}
    (hc : IsCompactOperator L) (hg : DifferentiableAt ℝ g x)
    (hf : ∀ y, f y = M (L (g y))) :
    IsCompactOperator (fderiv ℝ f x) := by
  have h : HasFDerivAt f (M ∘L L ∘L fderiv ℝ g x) x := by
    rw [funext hf]
    exact M.hasFDerivAt.comp x (L.hasFDerivAt.comp x hg.hasFDerivAt)
  rw [h.fderiv]
  exact (hc.comp_clm _).clm_comp M

end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
