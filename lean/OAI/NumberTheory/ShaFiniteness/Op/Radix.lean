module
public import OAI.NumberTheory.ShaFiniteness.Op.CRT

/-! # Radix decompositions -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable [NumberField K] [Nonempty S] {n : ℕˢ} [Fits S n]
variable {p q : Nat.Primes} {d e : ℝ}

/-- Two-base splitting with a locally invertible scalar. -/
private theorem split_aux {Z Y : Op S K G}
    (h : A.Good n) (hd : 0 ≤ d) (he : 0 ≤ e) (hc : A.cost n ≤ d+e)
    (zs : Z.Scalar) (ys : Y.Scalar) (zg : Z.Good n) (zc : Z.cost n ≤ e)
    (yi : ∀ v : FinEmb K p, Y.IntegralAt v) (inv : Z * Y = 1) :
    ∃ B C : Op S K G, A = Z * B + qpow n p d * C ∧ B.Good n ∧ C.Good n ∧
      B.cost n ≤ d ∧ C.cost n ≤ e ∧ B.Like A ∧ C.Like A := by
  obtain ⟨B,bl,bg,bc,bv⟩ := crt (p := p) (A := Y*A)
    (fun v => ⟨ys.pure.supp.mul h.supp, (yi v).mul (h.integralAt v)⟩) n hd
  have hv (v : FinEmb K p) : (A - Z*B).DivAt n v d := by
    have := (bv v).mul_left (zg.integralAt v)
    rwa [mul_sub, ←mul_assoc, inv, one_mul] at this
  have hb : (A - Z*B).cost n ≤ d+e :=
    (h.cost_sub_le (zg.mul bg)).trans (max_le hc ((zg.cost_mul_le bg).trans (by linarith)))
  obtain ⟨cg,cc⟩ := (h.sub (zg.mul bg)).div_cost hv he hb
  have b := bl.trans ((Like.refl A).scalar_mul ys)
  exact ⟨B,_, by rw [qpow_left_neg', add_sub_cancel], bg,cg,bc,cc,b,
    ((Like.refl A).sub (b.scalar_mul zs)).scalar_mul (scalar_qpow ..)⟩

theorem Good.split (h : A.Good n) (hp : p ≠ q) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hc : A.cost n ≤ d+e) :
    ∃ B C : Op S K G, A = qpow n q e * B + qpow n p d * C ∧ B.Good n ∧ C.Good n ∧
      B.cost n ≤ d ∧ C.cost n ≤ e ∧ B.Like A ∧ C.Like A :=
  split_aux h hd he hc (scalar_qpow ..) (scalar_qpow ..) (good_qpow n q he)
    (cost_qpow n q he).le (fun v => integralAt_qpow_other n q _ v hp.symm) (qpow_mul_neg ..)

theorem Good.radix (h : A.Good n) (p : Nat.Primes) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hc : A.cost n ≤ d+e) :
    ∃ B C : Op S K G, A = B + qpow n p d * C ∧ B.Good n ∧ C.Good n ∧
      B.cost n ≤ d ∧ C.cost n ≤ e ∧ B.Like A ∧ C.Like A := by
  simpa only [one_mul] using split_aux (p := p) h hd he hc scalar_one' scalar_one'
    good_one (by simpa) (fun _ => integralAt_one) (one_mul _)

end OAI.NumberTheory.ShaFiniteness.Op
