module

public import OAI.Yamabe.Manifolds.Alternating.ScalarWedge

namespace OAI

/-!
# Block triangular rule for exterior products

If the second factor annihilates the first block (here formulated
as being pulled back along a map killing that block), evaluation
on the concatenated tuple is the product of the two evaluations.
In particular this treats products of vector spaces.
-/

public section

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Alternating

variable {E F U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

theorem wedge_pull_append (B : U →L[ℝ] V →L[ℝ] W)
    (a : Alternating E U m) (b : Alternating F V n) (p : E →L[ℝ] F)
    (v : Fin m → E) (w : Fin n → E) (hv : ∀ i, p (v i) = 0) :
    wedge B a (pull p b) (Fin.append v w) =
      B (a v) (b (p ∘ w)) := by
  cases n with
  | zero =>
      rw [wedge_deg0_right, Fin.append_right_nil v w rfl, map_apply, to0_pull, apply_eq_to0 b]
      rfl
  | succ n =>
    induction m with
    | zero =>
        rw [wedge_deg0_left, castDegree_apply, Fin.append_left_nil v w rfl, map_apply,
          pull_apply, apply_eq_to0 a]
        rfl
    | succ m ih =>
        have h0 : Fin.append v w 0 = v 0 :=
          Fin.append_left v w 0
        have hk : contract (v 0) (pull p b) = 0 := by
          rw [contract_pull, hv]; simp
        have ht :
            (fun i : Fin (m + (n+1)) =>
              Fin.append v w (i.cast (Nat.succ_add m n).symm).succ) =
                Fin.append (fun i => v i.succ) w := by
          funext i
          refine Fin.addCases ?_ ?_ i
          · intro j
            rw [Fin.append_left]
            exact Fin.append_left v w j.succ
          · intro j
            have hj : ((Fin.natAdd m j).cast (Nat.succ_add m n).symm).succ =
                Fin.natAdd (m+1) j := by ext; simp; omega
            rw [hj, Fin.append_right, Fin.append_right]
        rw [apply_eq_contract, h0, contract_wedge, hk, wedge_zero_right, smul_zero,
          add_zero, castDegree_apply]
        erw [ht]
        rw [apply_eq_contract a v]
        exact ih _ _ (fun i => hv i.succ)

theorem wedge_append (B : U →L[ℝ] V →L[ℝ] W)
    (a : Alternating E U m) (b : Alternating F V n) (v : Fin m → E) (w : Fin n → F) :
    wedge B (pull (ContinuousLinearMap.fst ℝ E F) a) (pull (ContinuousLinearMap.snd ℝ E F) b)
      (Fin.append (fun i => (v i, 0)) (fun i => (0, w i))) =
        B (a v) (b w) :=
  wedge_pull_append B _ b _ _ _ (fun _ => rfl)

theorem scalarWedge_pull_append
    (a : Alternating E ℝ m) (b : Alternating F V n) (p : E →L[ℝ] F)
    (v : Fin m → E) (w : Fin n → E) (hv : ∀ i, p (v i) = 0) :
    scalarWedge a (pull p b) (Fin.append v w) = a v • b (p ∘ w) :=
  wedge_pull_append (ContinuousLinearMap.lsmul ℝ ℝ) a b p v w hv

theorem scalarWedge_append
    (a : Alternating E ℝ m) (b : Alternating F V n) (v : Fin m → E) (w : Fin n → F) :
    scalarWedge (pull (ContinuousLinearMap.fst ℝ E F) a) (pull (ContinuousLinearMap.snd ℝ E F) b)
      (Fin.append (fun i => (v i, 0)) (fun i => (0, w i))) =
        a v • b w :=
  wedge_append (ContinuousLinearMap.lsmul ℝ ℝ) a b v w

end Yamabe.Manifolds.Alternating

end

end OAI
