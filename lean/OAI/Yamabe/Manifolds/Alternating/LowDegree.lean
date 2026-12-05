module

public import OAI.Yamabe.Manifolds.Alternating.ScalarWedge

namespace OAI

/-!
# Small-degree evaluations
-/

public section

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

namespace Yamabe.Manifolds.Alternating

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

lemma to1_contract (x : E) (a : Alternating E V 2) (y : E) : to1 (contract x a) y = a ![x,y] := by
  rw [to1_apply, contract_apply]
  exact congrArg a (by ext i; fin_cases i <;> rfl)

private lemma eval3 (a : Alternating E V 3) (v : Fin 3 → E) :
    a v = contract (v 0) a ![v 1, v 2] := by
  rw [contract_apply]
  exact congrArg a (by ext i; fin_cases i <;> rfl)

private lemma eval4 (a : Alternating E V 4) (v : Fin 4 → E) :
    a v = contract (v 0) a ![v 1, v 2, v 3] := by
  rw [contract_apply]
  exact congrArg a (by ext i; fin_cases i <;> rfl)

lemma wedge_one_two (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 1) (b : Alternating E V 2)
    (v : Fin 3 → E) :
    wedge B a b v =
      B (to1 a (v 0)) (b ![v 1, v 2]) -
      B (to1 a (v 1)) (b ![v 0, v 2]) +
      B (to1 a (v 2)) (b ![v 0, v 1]) := by
  rw [eval3, contract_wedge, castDegree_rfl, wedge_deg0_left, castDegree_rfl, to0_contract,
    ContinuousAlternatingMap.add_apply, map_apply, ContinuousAlternatingMap.smul_apply,
    wedge_one_one, to1_contract, to1_contract]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_one, neg_one_smul]
  abel

lemma wedge_two_one (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 2) (b : Alternating E V 1)
    (v : Fin 3 → E) :
    wedge B a b v =
      B (a ![v 0, v 1]) (to1 b (v 2)) -
      B (a ![v 0, v 2]) (to1 b (v 1)) +
      B (a ![v 1, v 2]) (to1 b (v 0)) := by
  rw [wedge_comm, castDegree_rfl]
  norm_num only [Nat.mul_one, even_two.neg_one_pow, one_smul]
  rw [wedge_one_two]
  simp only [ContinuousLinearMap.flip_apply]
  abel

lemma contract_apply_pair (x : E) (a : Alternating E V 3) (y z : E) :
    contract x a ![y, z] = a ![x, y, z] := rfl

lemma wedge_one_three (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 1) (b : Alternating E V 3)
    (v : Fin 4 → E) :
    wedge B a b v =
      B (to1 a (v 0)) (b ![v 1, v 2, v 3]) -
      B (to1 a (v 1)) (b ![v 0, v 2, v 3]) +
      B (to1 a (v 2)) (b ![v 0, v 1, v 3]) -
      B (to1 a (v 3)) (b ![v 0, v 1, v 2]) := by
  rw [eval4, contract_wedge, castDegree_rfl, wedge_deg0_left, castDegree_rfl, to0_contract,
    ContinuousAlternatingMap.add_apply, map_apply, ContinuousAlternatingMap.smul_apply,
    wedge_one_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, contract_apply_pair]
  rw [pow_one, neg_one_smul]
  abel

lemma wedge_three_one (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 3) (b : Alternating E V 1)
    (v : Fin 4 → E) :
    wedge B a b v =
      B (a ![v 0, v 1, v 2]) (to1 b (v 3)) -
      B (a ![v 0, v 1, v 3]) (to1 b (v 2)) +
      B (a ![v 0, v 2, v 3]) (to1 b (v 1)) -
      B (a ![v 1, v 2, v 3]) (to1 b (v 0)) := by
  rw [wedge_comm, castDegree_rfl, ContinuousAlternatingMap.smul_apply, wedge_one_three]
  simp only [Nat.mul_one, (by norm_num : (-1:ℝ)^3 = -1), neg_one_smul, ContinuousLinearMap.flip_apply]
  abel

lemma wedge_two_two (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U 2) (b : Alternating E V 2)
    (v : Fin 4 → E) :
    wedge B a b v =
      B (a ![v 0, v 1]) (b ![v 2, v 3]) -
      B (a ![v 0, v 2]) (b ![v 1, v 3]) +
      B (a ![v 0, v 3]) (b ![v 1, v 2]) +
      B (a ![v 1, v 2]) (b ![v 0, v 3]) -
      B (a ![v 1, v 3]) (b ![v 0, v 2]) +
      B (a ![v 2, v 3]) (b ![v 0, v 1]) := by
  rw [eval4, contract_wedge, castDegree_rfl, ContinuousAlternatingMap.add_apply,
    (show (-1:ℝ)^(1+1) = 1 from even_two.neg_one_pow), one_smul, wedge_one_two, wedge_two_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, to1_contract]
  abel

lemma scalarWedge_one_two (a : Alternating E ℝ 1) (b : Alternating E V 2)
    (v : Fin 3 → E) :
    scalarWedge a b v =
      to1 a (v 0) • b ![v 1, v 2] -
      to1 a (v 1) • b ![v 0, v 2] +
      to1 a (v 2) • b ![v 0, v 1] :=
  wedge_one_two (ContinuousLinearMap.lsmul ℝ ℝ) a b v

lemma scalarWedge_two_one (a : Alternating E ℝ 2) (b : Alternating E V 1)
    (v : Fin 3 → E) :
    scalarWedge a b v =
      a ![v 0, v 1] • to1 b (v 2) -
      a ![v 0, v 2] • to1 b (v 1) +
      a ![v 1, v 2] • to1 b (v 0) :=
  wedge_two_one (ContinuousLinearMap.lsmul ℝ ℝ) a b v

lemma scalarWedge_one_three (a : Alternating E ℝ 1) (b : Alternating E V 3)
    (v : Fin 4 → E) :
    scalarWedge a b v =
      to1 a (v 0) • b ![v 1, v 2, v 3] -
      to1 a (v 1) • b ![v 0, v 2, v 3] +
      to1 a (v 2) • b ![v 0, v 1, v 3] -
      to1 a (v 3) • b ![v 0, v 1, v 2] :=
  wedge_one_three (ContinuousLinearMap.lsmul ℝ ℝ) a b v

lemma scalarWedge_three_one (a : Alternating E ℝ 3) (b : Alternating E V 1)
    (v : Fin 4 → E) :
    scalarWedge a b v =
      a ![v 0, v 1, v 2] • to1 b (v 3) -
      a ![v 0, v 1, v 3] • to1 b (v 2) +
      a ![v 0, v 2, v 3] • to1 b (v 1) -
      a ![v 1, v 2, v 3] • to1 b (v 0) :=
  wedge_three_one (ContinuousLinearMap.lsmul ℝ ℝ) a b v

lemma scalarWedge_two_two (a : Alternating E ℝ 2) (b : Alternating E V 2)
    (v : Fin 4 → E) :
    scalarWedge a b v =
      a ![v 0, v 1] • b ![v 2, v 3] -
      a ![v 0, v 2] • b ![v 1, v 3] +
      a ![v 0, v 3] • b ![v 1, v 2] +
      a ![v 1, v 2] • b ![v 0, v 3] -
      a ![v 1, v 3] • b ![v 0, v 2] +
      a ![v 2, v 3] • b ![v 0, v 1] :=
  wedge_two_two (ContinuousLinearMap.lsmul ℝ ℝ) a b v

end Yamabe.Manifolds.Alternating

end

end

end OAI
