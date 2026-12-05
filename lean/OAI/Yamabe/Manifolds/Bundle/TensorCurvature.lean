module
public import OAI.Yamabe.Manifolds.Bundle.TensorConnection
public import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Alternating.Basic

namespace OAI

/-! Curvature under bundle operations. -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Bundle

variable {s : Set X} {x : X} [RegularModel X 2]

section
variable {P : Bundle X G} {Q : Bundle X H} {A : Connection X G} {B : Connection X H}

/-- Curvature of a product connection. -/
theorem curvatureWithin_prod (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 2 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hB : Q.SmoothConnectionWithin 1 B s x)
    (v : Fin 2 → E) :
    (P.prod Q).curvatureWithin (Connection.prod A B) s x v =
      (P.curvatureWithin A s x v, Q.curvatureWithin B s x v) := by
  have hC := hA.prod hB hx hs (hP.of_le (by decide)) (hQ.of_le (by decide))
  ext
  · have h := curvatureWithin_push (SmoothGroupHom.fst G H) hx hs (hP.prod hQ) hC
    rw [Connection.push_fst, SmoothGroupHom.dLie_fst] at h
    exact DFunLike.congr_fun h.symm v
  · have h := curvatureWithin_push (SmoothGroupHom.snd G H) hx hs (hP.prod hQ) hC
    rw [Connection.push_snd, SmoothGroupHom.dLie_snd] at h
    exact DFunLike.congr_fun h.symm v

end

variable [CompleteSpace V] [CompleteSpace W] {P : VectorBundle X V} {Q : VectorBundle X W}
    {A : VectorConnection X V} {B : VectorConnection X W}

theorem curvatureWithin_hom (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 2 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hB : Q.SmoothConnectionWithin 1 B s x)
    (v : Fin 2 → E) (l : V →L[ℝ] W) :
    (P.hom Q).curvatureWithin (A.hom B) s x v l =
      (Q.curvatureWithin B s x v) ∘L l - l ∘L P.curvatureWithin A s x v := by
  have hC := hA.prod hB hx hs (hP.of_le (by decide)) (hQ.of_le (by decide))
  let ρ := (SmoothGroupHom.fst (V ≃L[ℝ] V) (W ≃L[ℝ] W)).arrowGL (SmoothGroupHom.snd _ _)
  rw [← Connection.push_prod_arrowGL, show P.hom Q = (P.prod Q).push ρ by rfl,
    curvatureWithin_push ρ hx hs (hP.prod hQ) hC, Alternating.map_apply,
    curvatureWithin_prod hx hs hP hQ hA hB]
  unfold ρ
  apply ContinuousLinearMap.ext
  intro w
  rw [SmoothGroupHom.dLie_arrowGL, SmoothGroupHom.dLie_fst, SmoothGroupHom.dLie_snd]
  rfl

theorem curvatureWithin_sum (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hQ : Q.RegularWithin 2 s x)
    (hA : P.SmoothConnectionWithin 1 A s x) (hB : Q.SmoothConnectionWithin 1 B s x)
    (v : Fin 2 → E) :
    (P.sum Q).curvatureWithin (A.sum B) s x v =
      (P.curvatureWithin A s x v).prodMap (Q.curvatureWithin B s x v) := by
  have hC := hA.prod hB hx hs (hP.of_le (by decide)) (hQ.of_le (by decide))
  let ρ := (SmoothGroupHom.fst (V ≃L[ℝ] V) (W ≃L[ℝ] W)).prodGL (SmoothGroupHom.snd _ _)
  rw [← Connection.push_prod_prodGL, show P.sum Q = (P.prod Q).push ρ by rfl,
    curvatureWithin_push ρ hx hs (hP.prod hQ) hC, Alternating.map_apply,
    curvatureWithin_prod hx hs hP hQ hA hB]
  unfold ρ
  apply ContinuousLinearMap.ext
  intro w
  rw [SmoothGroupHom.dLie_prodGL, SmoothGroupHom.dLie_fst, SmoothGroupHom.dLie_snd]
  rfl

end Bundle
end Yamabe.Manifolds

end

end OAI
