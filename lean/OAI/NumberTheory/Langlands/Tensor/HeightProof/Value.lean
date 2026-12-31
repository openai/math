module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs
import OAI.NumberTheory.Langlands.Tensor.Sparse
public import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-! Real price helpers. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical


variable {X Y K α ι : Type} [Field K] [Finite α]
  {A : Format X α} {t : α → K} {a b : Test X K} {p : Price X K}

theorem price_eq (hp : p.Law .trivial) (ha : a ≠ 0) : p a = ↑(value p a) := by
  have h : p a ≠ ⊥ := mt hp.bot.mp ha
  unfold value
  generalize p a = x at *
  cases x
  · contradiction
  · rfl

theorem eval_eq (hp : p.Law .trivial) (ht : t ≠ 0) :
    p.eval A t = ↑(value p (Test.mk A t)) := price_eq hp (by simpa)

theorem price_le (p : Price X K) (t) : p t ≤ ↑(value p t) := by
  unfold value; cases p t
  · exact bot_le
  · exact le_rfl

theorem value_nonneg (hp : p.Law .trivial) (t) : 0 ≤ value p t := by
  by_cases h : t = 0
  · simp [value, hp.bot.mpr h]
  rw [← WithBot.coe_le_coe, ← price_eq hp h]
  induction t using Test.ind with
  | _ A t =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Test.mk_eq_zero.mpr h)
    rw [WithBot.coe_zero, ← Tariff.charge_trivial hi]
    exact hp.entry_le ..

theorem value_one (hp : p.Law .trivial) : value p 1 = 0 := by simp [value, hp.one]

theorem value_mul (hp : p.Law .trivial) (ha : a ≠ 0) (hb : b ≠ 0) :
    value p (a * b) = value p a + value p b := by
  unfold value
  rw [hp.mul, price_eq hp ha, price_eq hp hb, ← WithBot.coe_add]
  rfl

theorem value_pow (hp : p.Law .trivial) (ha : a ≠ 0) (n : ℕ) :
    value p (a ^ n) = n * value p a := by
  unfold value
  rw [hp.pow, price_eq hp ha, ← WithBot.coe_natCast, ← WithBot.coe_mul]
  rfl

theorem price_relabel (p : Price Y K) (f : X → Y) (a : Test X K) :
    p (Test.relabel f a) = p.along f a := by
  induction a using Test.ind
  rw [Test.relabel_mk]
  exact (p.along_eval ..).symm

theorem value_relabel (p : Price Y K) (f : X → Y) (a : Test X K) :
    value p (Test.relabel f a) = value (p.along f) a := by simp only [value,price_relabel]

theorem eval_smul (hp : p.Law .trivial) {x : K} (hx : x ≠ 0) :
    p.eval A (x • t) = p.eval A t := by
  change p.eval A (fun i => x * t i) = _
  rw [hp.smul, Tariff.charge_trivial hx, zero_add]

theorem eval_smul_le (hp : p.Law .trivial) (x : K) :
    p.eval A (x • t) ≤ p.eval A t := by
  by_cases h : x = 0
  · rw [h, zero_smul, hp.bot_iff.mpr rfl]; exact bot_le
  rw [eval_smul hp h]

theorem eval_sum [Fintype ι] (hp : p.Law .trivial)
    {s : Finset X} (hs : s.Nonempty) (ha : A.On s)
    {u : ι → α → K} {b : ℝ} (hu : ∀ i, p.eval A (u i) ≤ b) :
    p.eval A (∑ i, u i) ≤ ↑(b + p.width .trivial s * Real.log (Fintype.card ι)) := by
  have h := hp.sum_le s hs ha u
  have he : (∑ i, u i) = fun a => ∑ᶠ i, u i a :=
    funext (by simp [finsum_eq_sum_of_fintype])
  rw [← he, show (Tariff.trivial (K := K)).side = 0 from rfl, mul_zero, add_zero] at h
  rw [← Nat.card_eq_fintype_card, WithBot.coe_add]
  exact h.trans (soft_le (hp.width_nonneg s) hu)

theorem eval_add (hp : p.Law .trivial)
    {s : Finset X} (hs : s.Nonempty) (ha : A.On s)
    {u v : α → K} {b : ℝ} (hu : p.eval A u ≤ b) (hv : p.eval A v ≤ b) :
    p.eval A (u+v) ≤ ↑(b + p.width .trivial s * Real.log 2) := by
  simpa using eval_sum hp hs ha (u := ![u,v]) (b := b) (fun i => by fin_cases i <;> simpa)

end OAI.NumberTheory.Langlands.Tensor.HeightProof
