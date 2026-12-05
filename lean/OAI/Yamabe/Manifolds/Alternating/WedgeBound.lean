module

public import OAI.Yamabe.Manifolds.Alternating.Wedge

namespace OAI

/-!
# Wedge estimates on subtuples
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

lemma wedge_bound_on (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n)
    {S : Set E} {c : ℝ}
    (h : ∀ x y, (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → ‖B (a x) (b y)‖ ≤ c)
    (v : Fin (m+n) → E) (hv : ∀ i, v i ∈ S) :
    ‖wedge B a b v‖ ≤ (m+n).choose m * c := by
  induction m generalizing n with
  | zero =>
    rw [wedge_deg0_left, castDegree_apply, map_apply,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
    exact h _ _ (fun i => Fin.elim0 i) (fun _ => hv _)
  | succ m ih =>
    induction n with
    | zero =>
      rw [wedge_deg0_right, map_apply, ContinuousLinearMap.flip_apply,
        Nat.choose_self (m+1), Nat.cast_one, one_mul]
      exact h _ _ hv (fun i => Fin.elim0 i)
    | succ n jh =>
      let v' : Fin (m + (n+1)) → E := fun i => v ((i.cast (Nat.succ_add m n).symm).succ)
      have left : ‖wedge B (contract (v 0) a) b v'‖ ≤ (m + (n+1)).choose m * c := by
        apply ih
        · intro x y hx hy
          rw [contract_apply]
          apply h _ _ _ hy
          intro i; cases i using Fin.cases
          · rw [Fin.cons_zero]; exact hv _
          · rw [Fin.cons_succ]; exact hx _
        · exact fun _ => hv _
      have right : ‖wedge B a (contract (v 0) b) (fun i => v i.succ)‖ ≤
          (m.succ + n).choose m.succ * c := by
        apply jh
        · intro x y hx hy
          rw [contract_apply]
          apply h _ _ hx
          intro i; cases i using Fin.cases
          · rw [Fin.cons_zero]; exact hv _
          · rw [Fin.cons_succ]; exact hy _
        · exact fun _ => hv _
      rw [apply_eq_contract, contract_wedge, ContinuousAlternatingMap.add_apply,
        castDegree_apply, ContinuousAlternatingMap.smul_apply]
      apply (norm_add_le ..).trans
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (add_le_add left right).trans ?_
      change _ ≤ ((m.succ + n).succ.choose m.succ : ℝ) * c
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Nat.succ_add m n]
      exact le_rfl

lemma wedge_bound (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n)
    (v : Fin (m+n) → E) {ca cb : ℝ}
    (ha : ∀ j : Fin m → Fin (m+n), ‖a (fun i => v (j i))‖ ≤ ca)
    (hb : ∀ j : Fin n → Fin (m+n), ‖b (fun i => v (j i))‖ ≤ cb) :
    ‖wedge B a b v‖ ≤ (m+n).choose m * ‖B‖ * ca * cb := by
  rw [mul_assoc, mul_assoc, ← mul_assoc ‖B‖]
  apply wedge_bound_on _ _ _ _ v (fun i => Set.mem_range_self i)
  intro x y hx hy
  choose r hr using hx
  choose s hs using hy
  rw [← funext hr, ← funext hs]
  apply (B.le_opNorm₂ ..).trans
  gcongr
  · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (ha r))
  · exact ha _
  · exact hb _

lemma scalarWedge_bound (a : Alternating E ℝ m) (b : Alternating E V n)
    (v : Fin (m+n) → E) {ca cb : ℝ}
    (ha : ∀ j : Fin m → Fin (m+n), ‖a (fun i => v (j i))‖ ≤ ca)
    (hb : ∀ j : Fin n → Fin (m+n), ‖b (fun i => v (j i))‖ ≤ cb) :
    ‖scalarWedge a b v‖ ≤ (m+n).choose m * ca * cb := by
  have hca : 0 ≤ ca := (norm_nonneg _).trans (ha (Fin.castAdd n))
  have hcb : 0 ≤ cb := (norm_nonneg _).trans (hb (Fin.natAdd m))
  refine (wedge_bound (ContinuousLinearMap.lsmul ℝ ℝ) a b v ha hb).trans ?_
  gcongr
  exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.opNorm_lsmul_le

end Yamabe.Manifolds.Alternating

end

end

end OAI
