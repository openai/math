module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Fair
import OAI.NumberTheory.Langlands.FinLaw.Stability
import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# From mismatch probability to reading distance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open FinLaw Real
variable {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B]

def mismatch (f g : A → C) := (unif A).prob {a | f a ≠ g a}

lemma mismatch_comm (f g : A → C) : mismatch f g = mismatch g f := by
  simp [mismatch, ne_comm]

lemma mismatch_self (f : A → C) : mismatch f f = 0 := by simp [mismatch]

lemma mismatch_triangle (f g h : A → C) :
    mismatch f h ≤ mismatch f g + mismatch g h := by
  classical
  simp only [mismatch, prob_eq_expect, Set.mem_ofPred_eq, ← expect_add]
  apply expect_mono
  intro a _
  split_ifs <;> norm_num
  grind

lemma mismatch_comp (f g : B → C) {e : A → B} (he : Fair e) :
    mismatch (fun a => f (e a)) (fun a => g (e a)) = mismatch f g := by
  rw [mismatch, mismatch, ← he, prob_map]
  rfl

lemma mismatch_slice (f g : A × B → C) {p : ℝ}
    (h : ∀ a, mismatch (fun b => f (a,b)) (fun b => g (a,b)) ≤ p) :
    mismatch f g ≤ p := by
  classical
  simp only [mismatch, prob_eq_expect, Set.mem_ofPred_eq, unif_prod, expect_prod] at h ⊢
  exact expect_le _ (fun a _ => h a)

private lemma leaf_cost {x : ℝ} (hx : 0 ≤ x) : negMulLog x ≤ 1 - x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  unfold negMulLog
  nlinarith [one_sub_inv_le_log_of_pos h, mul_inv_cancel₀ h.ne']

private lemma entropy_cost {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : binEntropy x ≤ 3 * √x := by
  have sq : √x * √x = x := mul_self_sqrt hx
  have a : negMulLog x = negMulLog (√x) * (2 * √x) := by
    unfold negMulLog
    rw [log_sqrt hx]
    linear_combination (log x)*sq
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, a]
  grw [leaf_cost (sqrt_nonneg _), leaf_cost (sub_nonneg.mpr h1)]
  nlinarith [sqrt_nonneg x]

variable [Finite C] [Nonempty C]

lemma cond_mismatch (f g : A → C) :
    (unif A).condEntropy f g ≤ (3 + log (Nat.card C)) * √(mismatch f g) := by
  refine (fano (unif A) f g id).trans ?_
  set p := mismatch f g
  change binEntropy p + p * _ ≤ _
  have p0 : 0 ≤ p := prob_nonneg ..
  have p1 : p ≤ 1 := prob_le_one ..
  have card : 0 ≤ log (Nat.card C) := log_nonneg (by exact_mod_cast Nat.card_pos)
  grw [entropy_cost p0 p1, add_mul]
  rw [mul_comm (log _)]
  gcongr
  rw [le_sqrt p0 p0]
  nlinarith

lemma fuzz_sq_mismatch (f g : A → C) {w : ℝ} (hw : 0 ≤ w) :
    fuzz w f g ^ 2 ≤ 4*w * (3 + log (Nat.card C)) * √(mismatch f g) := by
  have card : 0 ≤ log (Nat.card C) := log_nonneg (by exact_mod_cast Nat.card_pos)
  grw [fuzz, cond_mismatch f g, cond_mismatch g f, mismatch_comm g f, ← two_mul,
    mul_pow, sq_sqrt (by positivity)]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
