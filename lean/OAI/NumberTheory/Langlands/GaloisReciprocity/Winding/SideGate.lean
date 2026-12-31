module

public import OAI.NumberTheory.Langlands.Row.RowTest

/-!
# Reassociating at a side gate; generic tensor tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith

variable {R : Arith} {X A Z B : Row R.B}

def sideGate (X : Row R.B) (g : (A*Z).Iso B) :
    (X*A*Z).Iso (X*B) :=
  (Row.Iso.mulAssoc ..).trans ((Row.Iso.refl X).mul g)

lemma act_sideGate (L : LMS R.B) (g : (A*Z).Iso B)
    (x : L X) (y : L A) (z : L Z) :
    L.act (sideGate X g) (L.mul (L.mul x y) z) =
      L.mul x (L.act g (L.mul y z)) := by
  rw [sideGate,L.act_trans,L.act_mulAssoc,L.act_mul,L.act_refl]

variable [LengthComplete R.G]

lemma sideGate_right (X : Row R.B) (g : (A*Z).Iso B) (z : Z.bdl.Cut) :
    (sideGate X g).bdlGen.sub (((X*A).axes Z).right z) =
      (X.axes B).right (g.bdlGen.sub ((A.axes Z).right z)) := by
  rw [← Z.test_indicator_one z,← Row.test_right,← Row.test_right,
    ← Row.test_act, ← Row.test_act]
  rw [← R.generic.mul_zero_zero X A, act_sideGate, Row.test_right]

lemma sideGate_left_rect (g : (A*Z).Iso B) (x : X.bdl.Cut) (y : A.bdl.Cut) :
    (sideGate X g).bdlGen.sub (((X*A).axes Z).left ((X.axes A).rect x y)) =
      (X.axes B).rect x (g.bdlGen.sub ((A.axes Z).left y)) := by
  rw [← A.test_indicator_one y,
    Row.rebraid_rect _ (fun y => R.generic.act g (R.generic.mul y 0))
      (by simp) (fun _ _ => act_sideGate ..)]
  rw [Row.test_act, Row.test_left]

lemma sideGate_rect (g : (A*Z).Iso B) (x : X.bdl.Cut) (y : A.bdl.Cut)
    (z : Z.bdl.Cut) :
    (sideGate X g).bdlGen.sub (((X*A).axes Z).rect ((X.axes A).rect x y) z) =
      (X.axes B).rect x (g.bdlGen.sub ((A.axes Z).rect y z)) := by
  rw [IndepPair.rect,map_inf,sideGate_left_rect,sideGate_right]
  simp only [IndepPair.rect,map_inf,inf_assoc]

lemma rect_test (x : R.generic A) (y : R.generic B) (a b : ℝ) :
    (A.axes B).rect (A.test x a) (B.test y b) ≤
      (A*B).test (R.generic.mul x y) (a+b) := by
  unfold Row.test
  rw [Row.toScore_mul,Score2.toScore_tensor]
  exact (A.axes B).rect_le_ge_tensor ..

lemma test_cross (x : R.generic A) (y : R.generic B)
    {a b t : ℝ} (h : a + b < t) :
    (A*B).test (R.generic.mul x y) t ≤
      (A.axes B).left (A.test x a) ⊔ (A.axes B).right (B.test y b) := by
  unfold Row.test
  rw [Row.toScore_mul,Score2.toScore_tensor]
  refine le_trans (Score.ge_le_gt _ h) ?_
  rw [IndepPair.gt_tensor]
  refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
  rcases le_total a i with ha|ha
  · exact le_sup_of_le_left (inf_le_of_left_le
      (OrderHomClass.mono _ (Score.ge_antitone _ ha)))
  · have hb : b ≤ j := by grind
    exact le_sup_of_le_right (inf_le_of_right_le
      (OrderHomClass.mono _ (Score.ge_antitone _ hb)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
