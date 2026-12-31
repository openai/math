module

public import Mathlib.Analysis.Normed.Operator.Extend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic

/-!
# Spaces of label weights

We can work either with smooth weights (useful in conjunction with
Hecke methods and smooth representation decompositions) or with all
uniform limits of step weights.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Plaques Topology

structure Canvas {R : Roster} (D : Setting R) where
  space : Submodule ℂ (BFun D.D)
  min : D.plaques.weights ≤ space
  max : space ≤ D.plaques.simple.topologicalClosure
  stable (j : R.JAll) : ∀ ⦃x⦄, x ∈ space → act j x ∈ space

namespace Canvas

variable {R : Roster} {D : Setting R} (C : Canvas D)

def smooth (D : Setting R) : Canvas D where
  space := D.plaques.weights
  min := le_rfl
  max := inf_le_left
  stable j _ h := D.plaques.act_weights j h

def full (D : Setting R) : Canvas D where
  space := _
  min := inf_le_left
  max := le_rfl
  stable j := fun _ h => (map_mem_closure (act j).continuous
    h (fun _ h => D.plaques.act_simple j h))



def use (j : R.J) : C.space →L[ℂ] C.space :=
  ((act (R.wtDiag j)).comp C.space.subtypeL).codRestrict _ (fun y => C.stable _ y.property)

def rep : R.J →* Module.End ℂ C.space where
  toFun j := (C.use j).toLinearMap
  map_one' := LinearMap.ext fun _ => Subtype.ext (act_one _)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (act_mul ..)

lemma rep_smooth : (smooth D).rep = D.wtRep := rfl

def inc : D.plaques.weights →L[ℂ] C.space :=
  D.plaques.weights.subtypeL.codRestrict _ fun y => C.min y.property

lemma dense : DenseRange C.inc := (denseRange_inclusion_iff C.min).mpr
  (C.max.trans (Submodule.topologicalClosure_mono D.plaques.simple_le_weights))

lemma iso : Isometry C.inc := fun _ _ => rfl

def widen (x : D.plaques.weights →L[ℂ] ℂ) := x.extend C.inc

@[simp] lemma apply_inc (x) (z) : C.widen x (C.inc z) = x z := x.extend_eq C.dense C.iso.isUniformInducing _



lemma rep_inc (j : R.J) (z) : C.rep j (C.inc z) = C.inc (D.wtRep j z) := rfl

lemma ext {x y : C.space →L[ℂ] ℂ} (h : ∀ z, x (C.inc z) = y (C.inc z)) :
    x = y :=
  DFunLike.coe_injective (C.dense.equalizer x.continuous y.continuous (funext h))

def wider : (D.plaques.weights →L[ℂ] ℂ) →ₗ[ℂ] C.space →L[ℂ] ℂ where
  toFun := C.widen
  map_add' _ _ := C.ext fun z => by rw [add_apply, apply_inc, apply_inc, apply_inc]; rfl
  map_smul' _ _ := C.ext fun z => by rw [smul_apply, apply_inc, apply_inc]; rfl

lemma wider_inc (x) (z) : C.wider x (C.inc z) = x z := C.apply_inc x z

lemma norm_wider_le (x) : ‖C.wider x‖ ≤ ‖x‖ := by
  apply (C.wider x).opNorm_le_bound (norm_nonneg x)
  intro z
  exact C.dense.induction_on z
    (isClosed_le (C.wider x).continuous.norm (continuous_const.mul continuous_norm))
    (fun y => by rw [wider_inc]; exact x.le_opNorm y)

end Canvas
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
