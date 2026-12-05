module

public import OAI.Yamabe.Manifolds.Bundle.Tensors
public import OAI.Yamabe.Manifolds.SpaceFiniteDimensional

namespace OAI

/-!
# Finite-dimensional section tests

A hom section is regular iff its values on a regular frame of the source
are regular. One can also test against all regular sections of the
source, or test regularity of a vector section by all dual sections.
These are local tests: near a point in a bundle's chosen frame. Hence
they do not require bundle regularity (`RegularWithin`).
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {n : ℕ∞} {s : Set X} {x : X}

namespace Bundle

variable [FiniteDimensional ℝ E] {P : VectorBundle X E} {Q : VectorBundle X F}
  {u : X → E} {a : X → E →L[ℝ] F}

theorem smoothSectionWithin_hom_iff :
    (P.hom Q).SmoothSectionWithin n a s x ↔ ∀ v, Q.SmoothSectionWithin n (fun y => a y (P.frame x y v)) s x := by
  rw [smoothSectionWithin_iff, smoothWithin_clm_iff]
  apply forall_congr'
  intro v
  simp only [frame_hom_symm_apply, smoothSectionWithin_iff]

theorem smoothSectionAt_hom_iff :
    (P.hom Q).SmoothSectionAt n a x ↔ ∀ v, Q.SmoothSectionAt n (fun y => a y (P.frame x y v)) x := smoothSectionWithin_hom_iff

theorem smoothSectionWithin_hom_iff_apply :
    (P.hom Q).SmoothSectionWithin n a s x ↔
      ∀ u, P.SmoothSectionWithin n u s x → Q.SmoothSectionWithin n (fun y => a y (u y)) s x :=
  ⟨fun h _ hu => h.clm_apply hu, fun h => smoothSectionWithin_hom_iff.mpr fun _ => h _ (smoothSectionWithin_frame_apply smoothWithin_const)⟩

theorem smoothSectionAt_hom_iff_apply :
    (P.hom Q).SmoothSectionAt n a x ↔ ∀ u, P.SmoothSectionAt n u x → Q.SmoothSectionAt n (fun y => a y (u y)) x :=
  smoothSectionWithin_hom_iff_apply

theorem smoothSectionWithin_iff_dual :
    P.SmoothSectionWithin n u s x ↔ ∀ ξ, P.dual.SmoothSectionWithin n ξ s x → SmoothWithin n (fun y => ξ y (u y)) s x := by
  refine ⟨fun h _ hξ => smoothSectionWithin_one.mp (hξ.clm_apply h), fun h => ?_⟩
  rw [smoothSectionWithin_iff, smoothWithin_iff_dual]
  intro ξ
  simpa only [dual, frame_hom, ContinuousLinearEquiv.arrowCongr_apply, frame_one, cle_one_apply] using
    h (fun y => P.dual.frame x y ξ) (smoothSectionWithin_frame_apply smoothWithin_const)

theorem smoothSectionAt_iff_dual :
    P.SmoothSectionAt n u x ↔ ∀ ξ, P.dual.SmoothSectionAt n ξ x → SmoothAt n (fun y => ξ y (u y)) x :=
  smoothSectionWithin_iff_dual

variable {e : X → E ≃L[ℝ] E}

theorem SmoothFrameWithin.smoothSectionWithin_hom_basis {ι : Type*} [Fintype ι]
    (he : P.SmoothFrameWithin n e s x)
    (b : Module.Basis ι ℝ E) :
    (P.hom Q).SmoothSectionWithin n a s x ↔ ∀ i, Q.SmoothSectionWithin n (fun y => a y (e y (b i))) s x := by
  rw [(he.arrowCongr (smoothFrameWithin_frame (P := Q))).smoothSectionWithin_iff, smoothWithin_clm_basis b]
  simp only [ContinuousLinearEquiv.arrowCongr_symm, ContinuousLinearEquiv.arrowCongr_apply,
    ContinuousLinearEquiv.symm_symm, Bundle.smoothSectionWithin_iff]

theorem SmoothFrameWithin.smoothSectionWithin_hom_iff (he : P.SmoothFrameWithin n e s x) :
    (P.hom Q).SmoothSectionWithin n a s x ↔ ∀ v, Q.SmoothSectionWithin n (fun y => a y (e y v)) s x :=
  ⟨fun h _ => h.clm_apply (he.cle_apply smoothWithin_const),
    fun h => (he.smoothSectionWithin_hom_basis (Module.finBasis ℝ E)).mpr fun _ => h _⟩

end Bundle
end Yamabe.Manifolds

end

end

end OAI
