module

public import OAI.NumberTheory.Langlands.GradeSeq.Flow.Carries
import Mathlib.Tactic.Linarith

/-!
# Test bounds and antipodal translation rule
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GradeSeq

open Langlands

section
variable {I : Type*} {U : UFrame I} {w v : I → PosReal}
  (X : GradeSeq U) (D : WidthDiv U w v)
  (z : (X.win w).Flags) (x y : (X.win v).Flags)

lemma test_dilate {a : ℝ} (ha : 0 ≤ a) : X.test D z (dilate a x) = a * X.test D z x := by
  unfold test
  rw [((X.win v).isometry_repeatFlag _).dilate ((X.win v).repeatFlag_zero _),
    pairing_dilate_right _ _ ha]

lemma test_coneAdd : X.test D z x + X.test D z y ≤ X.test D z (coneAdd x y) := by
  unfold test
  rw [((X.win v).isometry_repeatFlag _).coneAdd ((X.win v).repeatFlag_zero _)]
  simp_rw [pairing_comm (X.grade D z)]
  exact pairing_coneAdd_ge ..

lemma test_dist : |X.test D z x - X.test D z y| ≤ dist x y * dist z 0 := by
  unfold test
  simp_rw [pairing_comm (X.grade D z)]
  exact (abs_pairing_sub_le ..).trans_eq (by
    rw [X.radius_grade, ((X.win v).isometry_repeatFlag _).dist_eq])

variable {X D} {a b c : (X.win w).Flags} {x y} {z' : (X.win v).Flags}

lemma Grades.translate (ha : X.Grades D a x) (hb : X.Grades D b y)
    (hc : X.Grades D c z')
    (p : ConeParallel b c a) (o : ConeOpposite y z') :
    X.Grades D (Langlands.coneAdd a b) (Langlands.coneAdd x y) := by
  apply ha.coneAdd hb
  linarith only [ha.pairing_le hb, ha.pairing_le hc, p.eq, o.sum_le x]
end

namespace Flow

variable {I : Type} {U : UFrame I} [U.CI] [CutRepAPI]
  {S : GradeSeq.{0, 0} U} {B : Batch.{0, 0} U} {w v : I → PosReal}
  {F : S.Flow w v B}
  {a b c : B.Path → (S.win w).Flags} {x y z : (S.win v).Flags}

lemma Carries.translate (ha : F.Carries a x) (hb : F.Carries b y) (hc : F.Carries c z)
    (p : ∀ i, ConeParallel (b i) (c i) (a i)) (o : ConeOpposite y z) :
    F.Carries (fun i ↦ Langlands.coneAdd (a i) (b i)) (Langlands.coneAdd x y) := by
  refine ⟨ha.1.coneAdd hb.1, ?_⟩
  rw [CutSeq.roll_coneAdd _ _ ha.1 hb.1, ← ha.2, ← hb.2]
  apply F.contraction.map_coneAdd (F.radius _)
  rw [ha.2, hb.2, CutSeq.pairing_roll _ _ ha.1 hb.1]
  have e : B.mean (fun i ↦ pairing (a i) (b i)) + B.mean (fun i ↦ pairing (a i) (c i)) = 0 := by
    rw [← Batch.mean_add, funext (fun i ↦ (p i).eq), Batch.mean_const]
  linarith only [ha.mean_pairing_le hb, ha.mean_pairing_le hc, e, o.sum_le x]

lemma Carries.dist_sq_le (ha : F.Carries a x) (hb : F.Carries b y)
    {r : ℝ} (h : ∀ i, dist (a i) (b i) ^ 2 ≤ r) : dist x y ^ 2 ≤ r := by
  rw [← ha.2, ← hb.2]
  refine (pow_le_pow_left₀ dist_nonneg (F.contraction.dist_le ..) 2).trans ?_
  rw [CutSeq.dist_roll_sq _ _ ha.1 hb.1]
  exact B.mean_le ((ha.1.dist hb.1).pow _) h

end Flow
end OAI.NumberTheory.Langlands.GradeSeq
