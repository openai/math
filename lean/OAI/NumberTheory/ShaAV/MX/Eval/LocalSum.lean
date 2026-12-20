module

public import OAI.NumberTheory.ShaAV.MX.Eval.Defs
public import OAI.NumberTheory.ShaAV.MX.Eval.Budget

/-!
# Summing local evaluation estimates

Each packet coefficient is ultimately a sum over atoms, with archimedean
loss bounded using the cardinality of the atom type. This costs another
geometric constant per degree (for fixed level and fixed `m`, as `n`
tends to infinity).
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC Real Classical

variable {X : AV} {w : World} {l m n : ℕ} {M r : ℝ}

lemma atom_sum_le (hM : baseSlack X w ≤ M) (hm : 4 ^ l * m ≤ m + n)
    {d e k : ℕ} (hd : d ≤ e * (m + n)) {f : Atom X l m n → ℂ}
    (hf : ∀ a, w.v (f a) ≤ exp r * M ^ (4 ^ l * m + n + d + k)) :
    w.v (∑ a, f a) ≤
      exp (r + ((m : ℝ) + n + k) * (((e : ℝ) + 4) * log M)) := by
  have hM' : 1 ≤ M := (Slack.one_le _ _).trans hM
  have hM'' : 0 < M := one_pos.trans_le hM'
  have hc : w.loss (Fintype.card (Atom X l m n)) ≤ M ^ (4 ^ l * m + n) := by
    rw [card_atom, Nat.cast_pow]
    cases w with
    | inf g =>
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        ((card_le_base X (.inf g)).trans hM) _
    | fin => exact one_le_pow₀ hM'
  refine (w.v_sum _ f (by positivity) (fun a _ => hf a)).trans ?_
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [mul_left_comm, ← pow_add]
  have hn : 4 ^ l * m + n + (4 ^ l * m + n + d + k) ≤ (m + n + k) * (e + 4) := by
    rw [add_mul (m+n), mul_add (m+n), mul_comm _ e, mul_add k]
    omega
  suffices exp r * M ^ ((m + n + k) * (e + 4)) = _ from
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM' hn)
        (exp_pos r).le) this.le
  rw [exp_add, ← mul_assoc, ← Nat.cast_add, ← Nat.cast_add,
    show (e : ℝ) + 4 = ((e + 4 : ℕ) : ℝ) by norm_cast, ← Nat.cast_mul,
    exp_nat_mul, exp_log hM'']

end SAV.MX
