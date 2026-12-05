module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace OAI

/-!
# Smooth least squares on finite-dimensional inner product spaces

Used for the infinitesimal gauge slice, and for a local inverse to the orbit action.
-/

public section

open ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

namespace Yamabe.Localization.InitialSolution.Exact

variable {L V : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Least-squares inverse when injective. -/
noncomputable def pinv (A : L →L[ℝ] V) : V →L[ℝ] L :=
  (A.adjoint ∘L A).inverse ∘L A.adjoint

private lemma invertible {A : L →L[ℝ] V} (hA : Function.Injective A) :
    (A.adjoint ∘L A).IsInvertible := by
  let f := (A.adjoint ∘L A).toLinearMap
  have h : Function.Injective f := A.adjoint_comp_self_injective_iff.mpr hA
  exact ⟨(LinearEquiv.ofBijective f ⟨h, LinearMap.surjective_of_injective h⟩)
    |>.toContinuousLinearEquiv, rfl⟩

lemma pinv_left {A : L →L[ℝ] V} (hA : Function.Injective A) (x : L) :
    pinv A (A x) = x :=
  (invertible hA).inverse_apply_self _

lemma inner_pinv {A : L →L[ℝ] V} (hA : Function.Injective A) (v : V) (x : L) :
    ⟪A x, v - A (pinv A v)⟫ = 0 := by
  have h : A.adjoint (A (pinv A v)) = A.adjoint v :=
    (invertible hA).self_apply_inverse _
  rw [← adjoint_inner_right, map_sub, h, sub_self, inner_zero_right]

lemma pinv_unique {A : L →L[ℝ] V} (hA : Function.Injective A) (v : V) (x : L)
    (h : ∀ y, ⟪A y, v - A x⟫ = 0) :
    pinv A v = x := by
  have k : A.adjoint v = (A.adjoint ∘L A) x :=
    ext_inner_left ℝ fun y => by
      rw [comp_apply, adjoint_inner_right, adjoint_inner_right,
        ← sub_eq_zero, ← inner_sub_right, h]
  rw [pinv, comp_apply, k, (invertible hA).inverse_apply_self]

lemma contDiffAt_pinv {A : L →L[ℝ] V} (hA : Function.Injective A) :
    ContDiffAt ℝ ω pinv A := by
  have hadj : ContDiffAt ℝ ω (adjoint : (L →L[ℝ] V) → (V →L[ℝ] L)) A :=
    (adjoint : (L →L[ℝ] V) ≃ₗᵢ[ℝ] _).contDiff.contDiffAt
  exact (((invertible hA).contDiffAt_map_inverse.comp (f := fun B => B.adjoint ∘L B) A
    (hadj.clm_comp contDiffAt_id)).clm_comp hadj)

lemma pinv_frame {A B : L →L[ℝ] V} (hA : Function.Injective A)
    (r : L ≃L[ℝ] L) (s : V ≃L[ℝ] V) (hs : ∀ v w, ⟪s v, s w⟫ = ⟪v,w⟫)
    (h : ∀ x, B (r x) = s (A x)) (v : V) :
    pinv B (s v) = r (pinv A v) := by
  have hB : Function.Injective B := by
    intro x y e
    obtain ⟨x, rfl⟩ := r.surjective x
    obtain ⟨y, rfl⟩ := r.surjective y
    rw [h, h] at e
    exact congrArg r (hA (s.injective e))
  apply pinv_unique hB
  intro x
  obtain ⟨x, rfl⟩ := r.surjective x
  rw [h, h, ← map_sub, hs, inner_pinv hA]

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
