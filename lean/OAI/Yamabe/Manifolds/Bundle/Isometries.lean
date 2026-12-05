module
public import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.Manifolds.SmoothVariants
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace OAI

/-!
# Isometric vector bundles

If all frame changes are isometric, pointwise norm is intrinsic.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle

variable {X : Type*} {n : ℕ∞} {s : Set X} {x : X}
  {E : Type*} [NormedAddCommGroup E]

section norm
variable [NormedSpace ℝ E]

/-- The bundle's chosen frames are isometric for the pointwise norm.
For instance, this holds when the bundle is induced by an isometric
representation. -/
@[expose]
def Isometric (P : VectorBundle X E) : Prop := ∀ x y v, ‖P.frame x y v‖ = ‖v‖

variable {P : VectorBundle X E}

@[simp]
theorem isometric_one : (1 : VectorBundle X E).Isometric := fun _ _ _ => rfl

theorem isometric_push {G : Type*} (R : Bundle X G) {ρ : G → (E ≃L[ℝ] E)}
    (h : ∀ g v, ‖ρ g v‖ = ‖v‖) : (R.push ρ).Isometric :=
  fun _ _ => h _

namespace Isometric

/-- Upgrade a frame map to a linear isometry. -/
@[expose]
def frame (h : P.Isometric) (x y : X) : E ≃ₗᵢ[ℝ] E :=
  ⟨(P.frame x y).toLinearEquiv, h x y⟩

theorem norm_frame (h : P.Isometric) (x y : X) (v : E) :
    ‖P.frame x y v‖ = ‖v‖ :=
  h x y v

theorem norm_frame_symm (h : P.Isometric) (x y : X) (v : E) :
    ‖(P.frame x y).symm v‖ = ‖v‖ :=
  (h.frame x y).symm.norm_map v

theorem pull (h : P.Isometric) {Y : Type*} (f : Y → X) : (P.pull f).Isometric :=
  fun _ _ => h _ _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : VectorBundle X F}

theorem sum (h : P.Isometric) (h' : Q.Isometric) : (P.sum Q).Isometric := by
  intro x y v
  rw [Prod.norm_def, Prod.norm_def v]
  exact congrArg₂ _ (h x y v.1) (h' x y v.2)

theorem hom (h : P.Isometric) (h' : Q.Isometric) : (P.hom Q).Isometric := by
  intro x y L
  change ‖(h'.frame x y : F →L[ℝ] F) ∘L L ∘L ((h.frame x y).symm : E →L[ℝ] E)‖ = ‖L‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

end Isometric

variable [TopologicalSpace X] [Space X] {f : X → E}

theorem SmoothSectionWithin.continuous_norm (hf : P.SmoothSectionWithin n f s x) (h : P.Isometric) :
    ContinuousWithinAt (fun y => ‖f y‖) s x := by
  simpa only [h.norm_frame_symm] using hf.smoothWithin.continuousWithinAt.norm

theorem SmoothSectionAt.continuous_norm (hf : P.SmoothSectionAt n f x) (h : P.Isometric) :
    ContinuousAt (fun y => ‖f y‖) x := by
  simpa only [continuousWithinAt_univ] using SmoothSectionWithin.continuous_norm hf h

theorem SmoothSectionOn.continuous_norm (hf : P.SmoothSectionOn n f s) (h : P.Isometric) :
    ContinuousOn (fun y => ‖f y‖) s :=
  fun x hx => (hf x hx).continuous_norm h

theorem SmoothSection.continuous_norm (hf : P.SmoothSection n f) (h : P.Isometric) :
    Continuous (fun y => ‖f y‖) :=
  continuous_iff_continuousAt.mpr fun x => (hf x).continuous_norm h

end norm

section inner
variable [InnerProductSpace ℝ E] {P : VectorBundle X E}

theorem Isometric.inner_frame (h : P.Isometric) (x y : X) (v w : E) :
    inner ℝ (P.frame x y v) (P.frame x y w) = inner ℝ v w :=
  (h.frame x y).inner_map_map v w

theorem Isometric.inner_frame_symm (h : P.Isometric) (x y : X) (v w : E) :
    inner ℝ ((P.frame x y).symm v) ((P.frame x y).symm w) = inner ℝ v w :=
  (h.frame x y).symm.inner_map_map v w

variable [TopologicalSpace X] [Space X] {f g : X → E}

@[aos]
theorem SmoothSectionWithin.inner (hf : P.SmoothSectionWithin n f s x)
    (hg : P.SmoothSectionWithin n g s x) (h : P.Isometric) :
    SmoothWithin n (fun y => inner ℝ (f y) (g y)) s x := by
  have h' : SmoothWithin n (fun y => Inner.inner ℝ ((P.frame x y).symm (f y)) ((P.frame x y).symm (g y))) s x :=
    (hf.smoothWithin.clm (innerSL ℝ)).clm_apply hg.smoothWithin
  simpa only [h.inner_frame_symm] using h'

@[aos]
theorem SmoothSectionWithin.norm_sq (hf : P.SmoothSectionWithin n f s x) (h : P.Isometric) :
    SmoothWithin n (fun y => ‖f y‖ ^ 2) s x := by
  simpa only [real_inner_self_eq_norm_sq] using hf.inner hf h

end inner
end Yamabe.Manifolds.Bundle

end

end OAI
