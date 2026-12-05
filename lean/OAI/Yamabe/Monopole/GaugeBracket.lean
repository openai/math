module

public import OAI.Yamabe.Monopole.GaugeAdjointIdentities
public import OAI.Yamabe.Monopole.QuaternionLieAdjoint
public import OAI.Yamabe.Manifolds.Lie.Bracket

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

open Manifolds
open scoped RealInnerProductSpace

namespace GaugeAlgebra

@[simp] theorem pr_bracket (i : Fin 3) (x y : GaugeAlgebra) :
    pr i (bracket x y) = Lie.ad Sp1 (pr i x) (pr i y) := by
  have h := (CoveringGaugeGroup.prG i).dLie_ad x y
  rw [CoveringGaugeGroup.dLie_prG] at h
  exact h

@[simp] theorem last_bracket (x y : GaugeAlgebra) : last (bracket x y) = 0 := by
  have h := CoveringGaugeGroup.lastG.dLie_ad x y
  rw [CoveringGaugeGroup.dLie_lastG, Lie.ad_eq_zero Circle] at h
  exact h

theorem bracket_skew (x y : GaugeAlgebra) : bracket x y = -bracket y x :=
  Lie.ad_skew CoveringGaugeGroup x y

theorem bracket_node (i : Node) (x y : GaugeAlgebra) :
    bracket x (node i y) = node i (bracket x y) := by
  apply ext_pr
  · intro j; by_cases h : some j = i <;> simp [h]
  · simp

theorem bracket_incl (i : Fin 3) (x : GaugeAlgebra) (y : ImaginaryQuaternion) :
    bracket x (incl i y) = incl i (Lie.ad Sp1 (pr i x) y) := by
  apply ext_pr
  · intro j; by_cases h : j = i <;> simp [h]
  · simp

@[simp] theorem bracket_circle (x : GaugeAlgebra) (t : ℝ) : bracket x (circle t) = 0 := by
  apply ext_pr <;> simp

@[simp] theorem bracket_circle_left (x : GaugeAlgebra) (t : ℝ) : bracket (circle t) x = 0 := by
  rw [bracket_skew, bracket_circle, neg_zero]

theorem inner_bracket (x y z : GaugeAlgebra) : ⟪bracket x y, z⟫ = -⟪y, bracket x z⟫ := by
  rw [inner_factors, inner_factors y]
  simp only [pr_bracket, last_bracket, zero_mul, mul_zero, add_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lie.ad_skew Sp1 (pr i x) (pr i y), inner_neg_left, Sp1.inner_lie_ad]

theorem bracket_bracket (x y z : GaugeAlgebra) :
    bracket (bracket x y) z = bracket x (bracket y z) - bracket y (bracket x z) :=
  (sub_eq_iff_eq_add.mpr (Lie.ad_ad CoveringGaugeGroup x y z)).symm

end GaugeAlgebra

end Yamabe.Monopole

end

end

end OAI
