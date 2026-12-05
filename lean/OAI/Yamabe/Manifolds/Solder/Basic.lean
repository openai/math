module

public import OAI.Yamabe.Manifolds.Solder.Forms
import OAI.Yamabe.Manifolds.Alternating.TopNorm

namespace OAI

/-! Pointwise facts about soldered frames and forms. -/

public section

noncomputable section
namespace Yamabe.Manifolds
open Filter Set Topology
open scoped Yamabe.NormedInstances

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {d p : ℕ}

namespace Solder

variable (θ : Solder X (Rn d))

open scoped RealInnerProductSpace

section Frame

variable {x : X} (hx : (θ x).IsInvertible)

include hx

lemma apply_frame (i : Fin d) : θ x (θ.frame x i) = Rn.basis d i :=
  hx.self_apply_inverse _

lemma metric_frame (i : Fin d) (v : TangentFiber X) :
    θ.metric x (θ.frame x i) v = θ x v i := by
  change ⟪θ x (θ.frame x i), θ x v⟫ = _
  rw [θ.apply_frame hx, Rn.basis_inner]

lemma metric_frame_frame (i j : Fin d) :
    θ.metric x (θ.frame x i) (θ.frame x j) = if i = j then 1 else 0 := by
  rw [θ.metric_frame hx, θ.apply_frame hx, Rn.basis_apply]

lemma frame_repr (v : TangentFiber X) :
    ∑ i, θ x v i • θ.frame x i = v := by
  apply hx.injective
  simp only [map_sum, map_smul, θ.apply_frame hx, Rn.sum_smul_basis]

lemma frame_length (i : Fin d) :
    (θ.metric x).length (θ.frame x i) = 1 := by
  rw [Gram.length, θ.metric_frame_frame hx, ite_eq_left rfl, Real.sqrt_one]

end Frame

variable (ω η : X → Alternating (TangentFiber X) V p) (x : X)

lemma unsolder_apply (v : Fin p → Rn d) :
    θ.unsolder ω x v = ω x ((θ x).inverse ∘ v) := rfl

lemma unsolder_apply_solder (hx : (θ x).IsInvertible) (v : Fin p → TangentFiber X) :
    θ.unsolder ω x (θ x ∘ v) = ω x v := by
  rw [unsolder_apply]
  apply congrArg (ω x)
  exact funext fun _ => hx.inverse_apply_self _

lemma pull_unsolder (hx : (θ x).IsInvertible) :
    Alternating.pull (θ x) (θ.unsolder ω x) = ω x :=
  ContinuousAlternatingMap.ext (θ.unsolder_apply_solder ω x hx)

lemma altNorm_nonneg : 0 ≤ θ.altNorm ω x := norm_nonneg _

lemma altNorm_sub_le :
    θ.altNorm (ω - η) x ≤ θ.altNorm ω x + θ.altNorm η x :=
  norm_sub_le (θ.unsolder ω x) (θ.unsolder η x)

lemma le_altNorm (hx : (θ x).IsInvertible) (v : Fin p → TangentFiber X) :
    ‖ω x v‖ ≤ θ.altNorm ω x * ∏ i, ‖θ x (v i)‖ := by
  rw [← θ.unsolder_apply_solder ω x hx v]
  exact (θ.unsolder ω x).le_opNorm _

lemma le_altNorm_frame (i : Fin p → Fin d) :
    ‖ω x (θ.frame x ∘ i)‖ ≤ θ.altNorm ω x := by
  have h := (θ.unsolder ω x).le_opNorm (fun j => Rn.basis d (i j))
  simp only [(Rn.basis d).orthonormal.1, Finset.prod_const_one, mul_one] at h
  rw [unsolder_apply] at h
  exact h

lemma altNorm_le (hx : (θ x).IsInvertible) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : Fin p → TangentFiber X, ‖ω x v‖ ≤ C * ∏ i, ‖θ x (v i)‖) :
    θ.altNorm ω x ≤ C := by
  apply (θ.unsolder ω x).opNorm_le_bound hC
  intro v
  rw [unsolder_apply]
  simpa only [Function.comp_def, hx.self_apply_inverse] using h (fun i => (θ x).inverse (v i))

lemma altNorm_of1 (f : X → (TangentFiber X →L[ℝ] V)) (x : X) :
    θ.altNorm (fun y => Alternating.of1 (f y)) x = ‖f x ∘L (θ x).inverse‖ := by
  unfold altNorm
  have h : θ.unsolder (fun y => Alternating.of1 (f y)) x = Alternating.of1 (f x ∘L (θ x).inverse) :=
    ContinuousAlternatingMap.ext fun _ => rfl
  rw [h, Alternating.of1, LinearIsometryEquiv.norm_map]

section Top

variable (ω : X → Alternating (TangentFiber X) V d) (x : X)

lemma topScalar_eq :
    θ.topScalar ω x = θ.unsolder ω x (Rn.basis d) := rfl

lemma apply_eq_det_smul_topScalar (hx : (θ x).IsInvertible) (v : Fin d → TangentFiber X) :
    ω x v = (Rn.basis d).toBasis.det (θ x ∘ v) • θ.topScalar ω x := by
  rw [← θ.unsolder_apply_solder ω x hx v]
  exact Alternating.apply_det (Rn.basis d).toBasis _ _

lemma norm_topScalar : ‖θ.topScalar ω x‖ = θ.altNorm ω x :=
  (Alternating.norm_eq_eval (Rn.basis d) (θ.unsolder ω x)).symm

end Top

end Solder
end Yamabe.Manifolds

end

end

end OAI
