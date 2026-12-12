module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions

/-! Appending a coordinate. -/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Function (update)

variable {I K : Type}

@[simp] lemma extend_some (x : I → K) (t : K) (i : I) :
    extend x t (some i) = x i :=
  rfl

@[simp] lemma extend_none (x : I → K) (t : K) :
    extend x t none = t :=
  rfl

lemma extend_update [DecidableEq I] (x : I → K) (t b : K) (i : I) :
    extend (update x i b) t = update (extend x t) (some i) b := by
  funext k
  cases k <;> simp [Function.update]

variable [Field K] [CharZero K] [DecidableEq I]

omit [DecidableEq I] in
lemma others_le_extend (x : I → K) (i : I) (t : K) :
    others x i ≤ others (extend x t) (some i) := by
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨some j, fun e => hj (Option.some.inj e), rfl⟩

lemma Move.append {x y : I → K} {d : K} {n : ℕ}
    (h : Move x y d n) (t : K) :
    Move (extend x t) (extend y t) d n := by
  cases h with
  | reflect i a =>
    rw [extend_update]
    exact .reflect (some i) a
  | invert i =>
    rw [extend_update]
    exact .invert (some i)
  | pair i j h =>
    rw [extend_update, extend_update]
    exact .pair (some i) (some j) (by simpa)
  | monic i p hm hd hc =>
    rw [extend_update]
    exact .monic (some i) p hm hd (fun n => others_le_extend _ _ _ (hc n))

lemma Generated.append [Fintype I] {x : I → K} {j : K} {l : Multiset ℕ}
    (h : Generated x j l) (t : K) (a : ℚ) :
    Generated (extend x t) (j / (t - a)) l := by
  induction h with
  | sep h =>
    obtain ⟨c, rfl⟩ := h
    refine .sep ⟨extend c a, ?_⟩
    simp only [Fintype.prod_option, extend_none, extend_some, div_eq_mul_inv]
    exact mul_comm ..
  | step move _ ih =>
    rw [mul_div_assoc]
    exact .step (move.append t) ih

end OAI.NumberTheory.Vojta.Unbounded.Switch
