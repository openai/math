module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Parameters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


def jump (W : ℝ) (j : ℕ) : ℝ := exp (W - j * log 2) / 4

def step (W : ℝ) (j : ℕ) (b : Bool) :=
  if b then jump W j else -jump W j

lemma jump_pos (W : ℝ) (j : ℕ) : 0 < jump W j := by unfold jump; positivity

lemma step_abs (W : ℝ) (j : ℕ) (b : Bool) : |step W j b| = jump W j := by
  cases b <;> simp [step, abs_of_pos (jump_pos ..)]

lemma step_succ (W : ℝ) (j : ℕ) (b : Bool) :
    step W (j+1) b = step (W-log 2) j b := by
  have : W - (↑(j+1 : ℕ) : ℝ) * log 2 = W - log 2 - j * log 2 := by push_cast; ring
  unfold step jump
  rw [this]

variable {n : ℕ} {W x : ℝ}

def axis (W : ℝ) (a : Fin n → Bool) :=
  ∑ i, step W i.val (a i)

def Inside (W : ℝ) (a : Fin n → Bool) (x : ℝ) : Prop :=
  |x - axis W a| < exp (W - n * log 2) / 2

lemma Inside.tail {a : Fin (n+1) → Bool} (h : Inside W a x) :
    Inside (W-log 2) (fun i => a i.succ) (x - step W 0 (a 0)) := by
  unfold Inside axis at *
  rw [Fin.sum_univ_succ] at h
  rw [Nat.cast_succ, show W - (n+1 : ℝ) * log 2 = W - log 2 - n * log 2 by ring] at h
  simpa only [Fin.val_zero, Fin.val_succ, step_succ, sub_sub] using h

lemma Inside.small {a : Fin n → Bool} (h : Inside W a x) : |x| < exp W / 2 := by
  induction n generalizing W x with
  | zero => simpa [Inside, axis] using h
  | succ n ih =>
    have ht := ih h.tail
    rw [exp_sub, exp_log (by norm_num)] at ht
    have he := step_abs W 0 (a 0)
    simp [jump] at he
    rw [← sub_add_cancel x (step W 0 (a 0))]
    exact (abs_add_le ..).trans_lt (by linarith)

lemma Inside.sign {a : Fin (n+1) → Bool} (h : Inside W a x) : a 0 = decide (0 < x) := by
  have ht := h.tail.small
  rw [exp_sub, exp_log (by norm_num), abs_lt] at ht
  cases h0 : a 0 <;> simp [h0, step, jump] at ht ⊢ <;> linarith

lemma Inside.unique {a b : Fin n → Bool} (ha : Inside W a x) (hb : Inside W b x) : a = b := by
  induction n generalizing W x with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have e := ha.sign.trans hb.sign.symm
    have t := ha.tail
    rw [e] at t
    funext i
    exact Fin.cases e (fun j => congrFun (ih t hb.tail) j) i

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
