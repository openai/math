module

public import OAI.NumberTheory.Langlands.Tensor.Restricts
public import OAI.NumberTheory.Langlands.Tensor.Tariff.Op

/-! # Products for prices -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

namespace WeakLaw

variable (h : p.WeakLaw τ)

include h

theorem mul (t u : Test X K) : p (t*u) = p t + p u := by
  induction t using Test.ind
  induction u using Test.ind
  rw [Test.mk_mul]
  exact h.prod ..

theorem one : p 1 = 0 :=
  (h.scalar 1).trans τ.charge_one

theorem bot {t : Test X K} : p t = ⊥ ↔ t = 0 := by
  induction t using Test.ind
  rw [Test.mk_eq_zero]
  exact h.bot_iff

theorem mul_many {ι : Type*} (s : Finset ι) (t : ι → Test X K) :
    p (∏ i ∈ s, t i) = ∑ i ∈ s, p (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert _ _ hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, h.mul, ih]

theorem pow (t : Test X K) (n : ℕ) : p (t^n) = ↑n * p t := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul, ih, nat_mul_price, nat_mul_price, succ_nsmul]

theorem pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (A : ∀ i, Format X (α i)) (t : ∀ i, α i → K) :
    p.eval (Format.pi A) (tpi t) = ∑ i, p.eval (A i) (t i) := by
  rw [eval, Test.mk_pi, h.mul_many]
  rfl

variable {α β : Type} [Finite α] [Finite β]

theorem eval_pow (A : Format X α) (t : α → K) (n : ℕ) :
    p.eval (A.pow n) (tpow t n) = ↑n * p.eval A t := by
  rw [eval, Test.mk_pow]
  exact h.pow ..

theorem smul (x : K) (A : Format X α) (t : α → K) :
    p.eval A (fun i => x * t i) = τ.charge x + p.eval A t := by
  rw [← h.scalar, ← h.prod]
  exact p.eval_equiv (Equiv.punitProd α).symm
    (fun _ _ _ => and_iff_right trivial) (fun _ => rfl)

theorem eval_neg (A : Format X α) (t : α → K) :
    p.eval A (-t) = p.eval A t := by
  change p.eval A (fun i => -t i) = _
  simpa using h.smul (-1) A t

end WeakLaw
end OAI.NumberTheory.Langlands.Tensor.Price
