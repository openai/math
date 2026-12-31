module

public import OAI.NumberTheory.Langlands.LMS.Pricing
public import OAI.NumberTheory.Langlands.LMS.Pricing.Recurrence
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Linarith

/-!
# Price balance

Tensor-compatible certificates convert comparisons satisfying a balance
recurrence into exact price inequalities.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Pricing.Book

variable {M : Type*} [CommMonoid M] {f : Floor M} (Q : Book f)

/-- For two target lower bounds get a common certificate floor. Its
witnesses can be used to transfer lower bounds under a given family of
comparisons, losing at most `K` times the comparison cost. -/
@[expose] def Certificates (near : M → M → ℝ → Prop) : Prop :=
  ∀ {x y : M} {r s : ℝ}, (r : EReal) < Q.price x → (s : EReal) < Q.price y →
    ∃ g : Floor M, ∃ K : ℝ, g.has x r ∧ g.has y s ∧
      ∀ u v c t, near u v c → g.has u t → ↑(t - K * c) ≤ Q.price v

variable {near : M → M → ℝ → Prop} {p q : ℝ}

private theorem weighted_elim (hp : 0 < p) (hq : 0 < q) {x y u v : M}
    (h : ∀ {a b d e : ℝ}, (a : EReal) < Q.price x → (b : EReal) < Q.price y →
      Q.cap u d → Q.cap v e → p * a + q * b ≤ p * d + q * e) :
    ↑p * Q.price x + ↑q * Q.price y ≤ ↑p * Q.price u + ↑q * Q.price v := by
  have hp' := EReal.coe_pos.mpr hp
  have hq' := EReal.coe_pos.mpr hq
  have h0 : (⊥ : EReal) < 0 := by simp
  by_cases hu : Q.price u = ⊤
  · have := EReal.mul_nonneg hq'.le (Q.price_nonneg v)
    rw [hu, EReal.mul_top_of_pos hp', EReal.top_add_of_ne_bot (h0.trans_le this).ne']
    exact le_top
  by_cases hv : Q.price v = ⊤
  · have := EReal.mul_nonneg hp'.le (Q.price_nonneg u)
    rw [hv, EReal.mul_top_of_pos hq', EReal.add_top_of_ne_bot (h0.trans_le this).ne']
    exact le_top
  have hd := EReal.coe_toReal hu (Q.price_ne_bot u)
  have he := EReal.coe_toReal hv (Q.price_ne_bot v)
  rw [← hd, ← he, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  refine EReal.add_le_of_forall_lt fun _ ha _ hb => ?_
  obtain ⟨a, la, ha⟩ := EReal.exists_between_coe_real ha
  obtain ⟨b, lb, hb⟩ := EReal.exists_between_coe_real hb
  refine (add_le_add la.le lb.le).trans ?_
  rw [mul_comm, ← EReal.div_lt_iff hp' (EReal.coe_ne_top _), ← EReal.coe_div] at ha
  rw [mul_comm, ← EReal.div_lt_iff hq' (EReal.coe_ne_top _), ← EReal.coe_div] at hb
  have := h ha hb (Q.price_le.mp hd.ge) (Q.price_le.mp he.ge)
  rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne'] at this
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  exact this

theorem balance (cert : Q.Certificates near) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    {x y u v : M}
    (h : Recurrence p q (fun k l => near (x ^ k * y ^ l) (u ^ k * v ^ l))) :
    ↑p * Q.price x + ↑q * Q.price y ≤ ↑p * Q.price u + ↑q * Q.price v := by
  refine Q.weighted_elim hp hq ?_
  intro a b d e ha hb hd he
  obtain ⟨g, K, ga, gb, transfer⟩ := cert ha hb
  suffices p * (a - d) + q * (b - e) ≤ 0 by linarith only [this]
  refine h.balance hp hq hpq K _ _ ?_
  intro k l c hc
  have low := transfer _ _ _ _ hc (g.mul (g.pow ga k) (g.pow gb l))
  have high := Q.price_le.mpr (Q.safe.mul (Q.pow hd k) (Q.pow he l))
  have := EReal.coe_le_coe_iff.mp (low.trans high)
  linarith only [this]

end OAI.NumberTheory.Langlands.LMS.Pricing.Book
