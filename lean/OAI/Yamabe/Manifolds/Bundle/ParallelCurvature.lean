module

public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Manifolds.Bundle.TensorCurvature
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Curvature along parallel maps
-/

public section

noncomputable section
namespace Yamabe.Manifolds

open Filter Set Topology
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {x : X} {s : Set X}

namespace Bundle

variable [RegularModel X ⊤] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {P : VectorBundle X V} {Q : VectorBundle X W}
  {A : VectorConnection X V} {B : VectorConnection X W}

omit [FiniteDimensional ℝ E] in
lemma curvatureWithin_apply_eq_zero_of_parallel (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    {a : X → V} (ha : P.SmoothSectionWithin 2 a s x)
    (hp : ∀ᶠ y in 𝓝[s] x, P.covariantDerivativeWithin A a s y = 0)
    (v : Fin 2 → E) :
    P.curvatureWithin A s x v (a x) = 0 := by
  have he : (fun y => Alternating.of1 (P.covariantDerivativeWithin A a s y)) =ᶠ[𝓝[s] x] 0 := by
    filter_upwards [hp] with y hy
    rw [hy, Alternating.of1_zero, Pi.zero_apply]
  rw [← covariantExteriorWithin_covariantDerivativeWithin hx hs hP hA ha, covariantExteriorWithin_congr _ _ hx he, covariantExteriorWithin_zero]
  rfl

omit [FiniteDimensional ℝ E] in
lemma curvatureWithin_parallel (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 2 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hB : Q.SmoothConnectionWithin 1 B s x)
    {a : X → V →L[ℝ] W} (ha : (P.hom Q).SmoothSectionWithin 2 a s x)
    (hp : ∀ᶠ y in 𝓝[s] x, (P.hom Q).covariantDerivativeWithin (A.hom B) a s y = 0)
    (v : Fin 2 → E) (w : V) :
    Q.curvatureWithin B s x v (a x w) = a x (P.curvatureWithin A s x v w) := by
  have h := curvatureWithin_apply_eq_zero_of_parallel hx hs (hP.hom hQ)
    (hA.hom hB hx hs (hP.of_le (by decide)) (hQ.of_le (by decide))) ha hp v
  rw [curvatureWithin_hom hx hs hP hQ hA hB, sub_eq_zero] at h
  exact DFunLike.congr_fun h w

omit [FiniteDimensional ℝ E] in
lemma curvatureWithin_metric (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    {g : X → Gram V} (hg : P.gram.SmoothSectionWithin 2 g s x)
    (hp : ∀ᶠ y in 𝓝[s] x, P.gram.covariantDerivativeWithin A.gram g s y = 0)
    (v : Fin 2 → E) (w z : V) :
    g x (P.curvatureWithin A s x v w) z + g x w (P.curvatureWithin A s x v z) = 0 := by
  have h0 : (1 : VectorBundle X ℝ).SmoothConnectionWithin 1 0 s x := smoothConnectionWithin_one_iff.mpr smoothSectionWithin_zero
  have h := curvatureWithin_parallel hx hs hP (hP.hom regularWithin_one) hA
    (hA.hom h0 hx hs (hP.of_le (by decide)) regularWithin_one) hg hp v w
  rw [← h, curvatureWithin_hom hx hs hP regularWithin_one hA h0, curvatureWithin_zero_one]
  exact sub_add_cancel _ _

end Bundle

end Yamabe.Manifolds

end

end

end OAI
