module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeightBasic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.NumberTheory.Langlands.QuatStr.Rank

/-!
# Cross weight on a compression
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open InnerProductSpace ContinuousLinearMap
open scoped PTensor

attribute [local instance] InnerProductSpace.complexToReal

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  {Q : QuatStr E} {R : QuatStr F} {L : E →L[ℝ] F}
variable (h : ∀ q x, R.act q (L x) = L (Q.act q x))
include h

private lemma turn (q : Q4) (y : F) : Q.act q (L.adjoint y) = L.adjoint (R.act q y) := by
  refine ext_inner_right ℝ fun x => ?_
  obtain ⟨x,rfl⟩ := (Q.act q).surjective x
  rw [LinearIsometryEquiv.inner_map_map, adjoint_inner_left, adjoint_inner_left, ← h,
    LinearIsometryEquiv.inner_map_map]

private lemma clip_one (x y : F) (v : E) :
    Q.proj (rankOne ℝ (L.adjoint y) (L.adjoint x)) v =
      L.adjoint (R.proj (rankOne ℝ y x) (L v)) := by
  simp_rw [QuatStr.proj_rankOne_sum, smul_apply, sum_apply, rankOne_apply, turn h,
    adjoint_inner_left, map_smul, map_sum]
  simp_rw [map_smul]

public lemma crossProj_clip (t : F ⊗π[ℝ] F) (v : E) :
    crossProj Q (PTensor.map L.adjoint L.adjoint t) v =
      L.adjoint (crossProj R t (L v)) := by
  induction t using PTensor.induction_on with
  | closed =>
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul x y =>
    rw [PTensor.map_tmul,crossProj_tmul,crossProj_tmul]
    exact clip_one h x y v
  | add _ _ i j =>
    rw [map_add,map_add,add_apply,i,j,map_add,add_apply,map_add]

end OAI.NumberTheory.Langlands.HeckeLFunctions
