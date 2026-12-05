module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Module

namespace OAI

/-!
# Matter-node multiplicity two

For each gauge node there are two quaternionic matter symmetries `j` and `k`
commuting with the node action but anti-commuting with each other, where
`j ^ 2 = 1` and `k` also comes from the gauge action. The ±1 eigenspaces of
`j` are then preserved by that node, and interchanged by `k`.
-/

namespace Yamabe.Index.GaugeSign
noncomputable section
public section

section Ring

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Projection onto one eigenspace. -/
@[expose] def positiveProjection (j : R) : R := (2 : ℝ)⁻¹ • (1 + j)

/-- Mate for the sign certificate: `g` on one eigenspace, identity on the other. -/
@[expose] def positiveRestriction (j g : R) : R := 1 + (g - 1) * positiveProjection j

lemma positiveRestriction_one (j : R) : positiveRestriction j 1 = 1 := by simp [positiveRestriction]

lemma positiveProjection_compl (j : R) : positiveProjection j + positiveProjection (-j) = 1 := by
  unfold positiveProjection
  module

lemma commute_positiveProjection {g j : R} (h : Commute j g) : Commute (positiveProjection j) g :=
  ((Commute.one_left g).add_left h).smul_left _

lemma commute_positiveRestriction {g j t : R} (hj : Commute j t) (hg : Commute g t) :
    Commute (positiveRestriction j g) t :=
  (Commute.one_left _).add_left <|
    (hg.sub_left (Commute.one_left _)).mul_left (commute_positiveProjection hj)

lemma positiveProjection_orthog {j : R} (hj : j * j = 1) :
    positiveProjection j * positiveProjection (-j) = 0 := by
  unfold positiveProjection
  rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, mul_neg, hj]
  module

lemma positiveRestriction_mul_positiveRestriction {g j : R} (hj : j * j = 1) (h : Commute j g) :
    positiveRestriction j g * positiveRestriction (-j) g = g := by
  unfold positiveRestriction
  have hc := commute_positiveProjection (h.sub_right (Commute.one_right _))
  have hz : positiveProjection j * ((g - 1) * positiveProjection (-j)) = 0 := by
    rw [hc.left_comm, positiveProjection_orthog hj, mul_zero]
  rw [mul_add, mul_one, add_mul (1 : R), one_mul, mul_assoc (g - 1), hz, mul_zero, add_zero,
    add_assoc, ← mul_add, positiveProjection_compl, mul_one, add_comm, sub_add_cancel]

lemma positiveRestriction_cert {g j k : R} (hj : j * j = 1) (hkj : k * j = -j * k) (hjg : Commute j g)
    (hkg : Commute k g) :
    positiveRestriction j g * k * positiveRestriction j g = g * k := by
  have hp : k * positiveProjection j = positiveProjection (-j) * k := by
    unfold positiveProjection
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hkj]
  have hm : k * positiveRestriction j g = positiveRestriction (-j) g * k := by
    unfold positiveRestriction
    rw [mul_add, add_mul (1 : R), mul_one, one_mul,
      (hkg.sub_right (Commute.one_right _)).left_comm, hp, mul_assoc]
  rw [mul_assoc, hm, ← mul_assoc, positiveRestriction_mul_positiveRestriction hj hjg]

end Ring

end
end
end Yamabe.Index.GaugeSign

end OAI
