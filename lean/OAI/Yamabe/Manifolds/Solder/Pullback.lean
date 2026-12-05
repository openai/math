module

public import OAI.Yamabe.Manifolds.Solder.Forms
public import OAI.Yamabe.Manifolds.OrthogonalAction.OrientationAction
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
import OAI.Yamabe.Manifolds.Solder.Basic
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.Alternating.Isometry
import OAI.Yamabe.Manifolds.Alternating.TopDegree

namespace OAI

/-! Naturality under pullback and behavior under rotations. -/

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

section Pull

variable {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (θ : Solder Y (Rn d))
  (f : X → Y) (s : Set X) {x : X}

lemma frame_pullWithin (hf : (diffWithin f s x).IsInvertible) (i : Fin d) :
    (θ.pullWithin f s).frame x i = (diffWithin f s x).inverse (θ.frame (f x) i) :=
  hf.inverse_comp_apply_of_right

lemma diffWithin_frame_pullWithin (hf : (diffWithin f s x).IsInvertible) (i : Fin d) :
    diffWithin f s x ((θ.pullWithin f s).frame x i) = θ.frame (f x) i := by
  rw [θ.frame_pullWithin f s hf, hf.self_apply_inverse]

lemma unsolder_pullFormWithin (ω : Form Y V p) (hf : (diffWithin f s x).IsInvertible) :
    (θ.pullWithin f s).unsolder (pullFormWithin f s ω) x = θ.unsolder ω (f x) := by
  change Alternating.pull (θ (f x) ∘L diffWithin f s x).inverse
    (Alternating.pull (diffWithin f s x) (ω (f x))) = _
  rw [hf.inverse_comp_of_right, ← Alternating.pull_comp, ← ContinuousLinearMap.comp_assoc,
    hf.self_comp_inverse, ContinuousLinearMap.id_comp]
  rfl

lemma altNorm_pullFormWithin (ω : Form Y V p) (hf : (diffWithin f s x).IsInvertible) :
    (θ.pullWithin f s).altNorm (pullFormWithin f s ω) x = θ.altNorm ω (f x) :=
  congrArg norm (θ.unsolder_pullFormWithin f s ω hf)

lemma topScalar_pullFormWithin (ω : Form Y V d) (hf : (diffWithin f s x).IsInvertible) :
    (θ.pullWithin f s).topScalar (pullFormWithin f s ω) x = θ.topScalar ω (f x) := by
  rw [topScalar_eq, topScalar_eq, θ.unsolder_pullFormWithin f s ω hf]

end Pull
end Solder

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [OrthogonalAction G (Rn d)]

namespace OrthogonalAction

lemma norm_pull_rot (g : G) (a : Alternating (Rn d) V p) :
    ‖Alternating.pull (rot G (Rn d) g).toContinuousLinearMap a‖ = ‖a‖ := by
  refine Alternating.norm_pull_isometry _ (rot G (Rn d) g).surjective (fun x => ?_) a
  have h : inner ℝ ((rot G (Rn d) g) x) ((rot G (Rn d) g) x) = inner ℝ x x :=
    OrthogonalAction.iso g x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma pull_rot_top [Oriented G (Rn d)] (g : G) (a : Alternating (Rn d) V d) :
    Alternating.pull (rot G (Rn d) g).toContinuousLinearMap a = a := by
  rw [Alternating.pull_end Rn.finrank, Oriented.det, one_smul]

end OrthogonalAction

namespace Solder

variable (θ : Solder X (Rn d)) (k : X → G)

lemma frame_rotate (x : X) (i : Fin d) :
    (θ.rotate k).frame x i =
      (θ x).inverse ((OrthogonalAction.rot G (Rn d) (k x)).symm (Rn.basis d i)) := by
  rw [frame, rotate, ContinuousLinearMap.inverse_equiv_comp]
  rfl

lemma unsolder_rotate (ω : Form X V p) (x : X) :
    (θ.rotate k).unsolder ω x =
      Alternating.pull (OrthogonalAction.rot G (Rn d) (k x)⁻¹).toContinuousLinearMap (θ.unsolder ω x) := by
  rw [unsolder, rotate, ContinuousLinearMap.inverse_equiv_comp, map_inv]
  rfl

lemma altNorm_rotate (ω : Form X V p) : (θ.rotate k).altNorm ω = θ.altNorm ω := by
  funext x
  rw [altNorm, unsolder_rotate, OrthogonalAction.norm_pull_rot]
  rfl

variable [OrthogonalAction.Oriented G (Rn d)]

lemma unsolder_rotate_top (ω : Form X V d) :
    (θ.rotate k).unsolder ω = θ.unsolder ω := by
  funext x
  rw [unsolder_rotate, OrthogonalAction.pull_rot_top]

lemma topScalar_rotate (ω : Form X V d) :
    (θ.rotate k).topScalar ω = θ.topScalar ω := by
  funext x
  rw [topScalar_eq, topScalar_eq, unsolder_rotate_top]

end Solder
end Yamabe.Manifolds

end

end

end OAI
