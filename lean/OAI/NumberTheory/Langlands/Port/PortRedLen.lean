module

public import OAI.NumberTheory.Langlands.Port.PortGrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedLen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
import OAI.NumberTheory.Langlands.Port.PortLatSimilarity
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.CutsGap

/-! # Window length scales through ports -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith Place

variable {R : Arith} {v : R.Place} {A B : R.Bundle}

theorem redLen_port (p : BPort A B) (ha : 0 < A.rank)
    (a b : ℝ) (X : (v.redPP a b).pred A.inB) :
    v.redLen a b ((v.redTensor a b).port p X) = (B.rank / A.rank) * v.redLen a b X := by
  have h := p.rank_lat ha (v.grow a b A X)
  rw [p.lat_grow, v.rank_grow, v.rank_grow, mul_add, ← mul_assoc, div_mul_cancel₀ _ ha.ne'] at h
  exact add_left_cancel h

theorem eval_redLen_port (p : BPort A B) (ha : 0 < A.rank)
    (e : v.Eval) (a b : ℝ) (X : (v.redPP a b).pred A.inB) :
    e.redLen a b ((v.redTensor a b).port p X) = (B.rank / A.rank) * e.redLen a b X := by
  obtain ⟨D,i,rfl⟩ := p.exists_bmk
  rw [← passive_rank ha i, bmk, TensorPP.port_mk, (e.redLen a b).map_iso_hom, e.redLen_cyl]
  exact mul_comm ..

/-- Scaling of window disagreements extends to eval lengths. -/
theorem eval_len_sup_cut (p : BPort A B) (ha : 0 < A.rank)
    (s : Specialization v) [s.Good] (a b : ℝ) (e : v.Eval) (X Y : A.Cut) :
    e.len (s.sp a b B (p.cut X) ⊔ s.sp a b B (p.cut Y)).obj =
      (B.rank / A.rank) * e.len (s.sp a b A X ⊔ s.sp a b A Y).obj := by
  rw [p.sp_cut, p.sp_cut, ← TensorPP.port_sup]
  exact p.eval_redLen_port ha e a b _

end OAI.NumberTheory.Langlands.Port
