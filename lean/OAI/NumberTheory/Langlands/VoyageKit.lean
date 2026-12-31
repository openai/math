module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Voyage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.UniqueLoc
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Arithmetic of sections; observations on voyages
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith LMS

namespace Arith

variable (R : Arith) [BsClosed R] [Compatible R] (A : Row R.Bs)

theorem hnSection_deg : A.dim * rk (R.hnSection A) = A.asB.bdl.deg := by
  change A.asB.dim * rk (R.hnFlag A) = _
  rw [← Row.mean_toScore, toScore_hnFlag]
  rw [show A.asB.bdl.hn = A.asB.bdl.degree.hn from rfl, Degree.mean_hn,
      Degree.total, Bundle.degree_apply, Bundle.d_top, EReal.toReal_coe]

theorem hnSection_profit (t : ℝ) :
    A.dim * gap (R.hnSection A) (shift 0 t) = A.asB.bdl.degree.profit t := by
  change A.asB.dim * gap (R.hnFlag A) (shift 0 t) = _
  rw [gap_eq, mul_sub, ← Row.mean_toScore, ← Row.mean_toScore]
  have h : (0 : Score A.asB.bdl.Cut).L1 := (Score2.l2 0).l1
  rw [map_sup, Row.toScore_shift, Row.toScore_zero, Degree.profit_eq_callPayoff,
    ← Score.diffLaw_zero, Score.callPayoff_diffLaw (Degree.hn_l1 _) h]
  rw [Score2.toScore_sup, toScore_hnFlag]; rfl

theorem hnSection_bounded : IsScalarBound 0 (R.hnSection A) := by
  change IsScalarBound 0 (R.hnFlag A)
  have e (t : ℝ) : (A.asB.toScore (shift 0 t)).toScore = Score.constant t := by
    rw [Row.toScore_shift, Row.toScore_zero]
    change Score.addConst 0 _ = _
    rw [Score.addConst_eq_add, zero_add]
  obtain ⟨t, -, ht⟩ :=
    (Bundle.boundedSlopes_iff_bounded.mp A.boundedSlopes_asB).exists_inRange
  rw [Score.InRange, ← e, ← e, ← toScore_hnFlag] at ht
  exact ⟨t, A.asB.toScore.le_iff_le.mp ht.1, A.asB.toScore.le_iff_le.mp ht.2⟩

end Arith

namespace Voyage

variable [CompletionTheory.{0}] [HaveCanSpec]
  {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Fintype I]
  {T : I → LMS C} {w : I → ℝ}
  {c : Conductor T w} {R S : Arith} [Full R] [BsClosed R] [Full S]
  {u : I → S.Place} (f : Voyage c u)

theorem neutral (A) (h : c.k A = 0) : (f.F.row A).bdl.Neutral where
  deg := by rw [f.deg, h, rk_zero, mul_zero]
  nonpos x := by
    have k := (f.F.row A).bdl.degree.net_le_profit 0 x
    rw [Degree.net, Bundle.degree_apply, zero_mul, EReal.coe_zero, sub_zero] at k
    have b := f.profit A 0
    rw [h, shift_zero, gap_self, mul_zero] at b
    exact k.trans (by exact_mod_cast b)

variable (o : Origin c R) (m : Map R S)
  (j : TI (o.r.seq f.F).toTFun (R.bs.inclR.seq m.bundleR).toTFun)

private noncomputable def along (i : I)
    (k : TI (o.r.seq f.F).toTFun (R.bs.inclR.seq m.bundleR).toTFun) :
    ((o.v i).system.pull R.bs.inclR).Embedding
      ((u i).system.pull (R.bs.inclR.seq m.bundleR)) :=
  ((o.loc i).transPull (f.loc i)).trans
    ((u i).system.pullBridge _ _ k (RowFun.grade_unique_bdl ..))

include j in
theorem agrees_place (i) : m.place (o.v i) = u i :=
  m.place_of_embedding (f.along o m i j) ((f.weight i).trans (o.weight i).symm)

theorem agrees_loc (i) (h : m.place (o.v i) = u i) {A}
    (x : (o.v i).system.pull R.bs.inclR A) :
    f.loc i (o.loc i x) =
      (u i).system.act ((o.r.seq f.F).bridge _ j (RowFun.grade_unique_bdl ..) A).symm
        (m.loc h x) := by
  rw [← m.eq_loc (f.along o m i j) h A x]
  exact ((u i).system.act_symm_act _ _).symm

end Voyage

end OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands

theorem Rows.Regular.mixable (C : Ac) [Tensor C] [Rows C] [Rows.Regular C] :
    Rows.Mixable C where
  orthog h := False.elim (h (Row.same ..))
  span X := by
    by_cases h : IsZeroA X
    · exact .zero h
    exact .row (Row.of h)

end OAI.NumberTheory.Langlands
