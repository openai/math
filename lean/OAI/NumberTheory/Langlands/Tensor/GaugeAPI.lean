module

public import OAI.NumberTheory.Langlands.Tensor.Test.Product
public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# Tensor gauges

Separation of additive prices under rather weak hypotheses, covering
both spectral comparison and local-envelope constructions.

A gauge uses no additivity *or subadditivity* for tensor products. For
ordinary sums it need only satisfy a crude bound (max plus constant) on
each finite set of sites, still valid in arbitrary tensor-product context.
We preserve **all** upper bounds comparing prices of two tests in arbitrary
product context, so e.g. subadditivity for products lets us extract an
additive price everywhere below the given price.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K]

/-- Weak hypotheses for extracting additive prices. The constant in
`crude` is meant to depend on the set of sites only. -/
structure Gauge (p : Price X K) (τ : Tariff K) (c : Finset X → ℝ) : Prop
    extends MatrixLaw p τ where
  unit : p 1 = 0
  crude : ∀ {α} [Finite α] (s : Finset X), s.Nonempty →
    ∀ (A : Format X α), A.On s → ∀ (t u : α → K) (z : Test X K),
    p (Test.mk A (t + u) * z) ≤ max (p (Test.mk A t * z)) (p (Test.mk A u * z)) + ↑(c s)

/-- Going from test x to test y costs at most a, even in context z. -/
def Increase (p : Price X K) (x y : Test X K) (a : WithBot ℝ) : Prop :=
  ∀ z, p (y * z) ≤ p (x * z) + a

def Inherits (q p : Price X K) : Prop :=
  ∀ ⦃x y a⦄, p.Increase x y a → q.Increase x y a

def Subadd (p : Price X K) : Prop :=
  ∀ x y, p (x * y) ≤ p x + p y

theorem Increase.eval {p : Price X K} {x y a} (h : p.Increase x y a) :
    p y ≤ p x + a := by simpa only [mul_one] using h 1

theorem Inherits.le {q p : Price X K} (h : q.Inherits p)
    (hq : q 1 = 0) (hp : p.Subadd) (x : Test X K) : q x ≤ p x := by
  suffices p.Increase 1 x (p x) by
    simpa only [hq, zero_add] using (h this).eval
  intro z
  rw [one_mul, add_comm]
  exact hp x z

end OAI.NumberTheory.Langlands.Tensor.Price

namespace OAI.NumberTheory.Langlands.Tensor

class UpgradeAPI : Prop where
  /-- Additive gauge satisfies the weak laws. -/
  weakLaw : ∀ {X K} [Field K] [Nonempty X] {τ} {c} {p : Price X K},
    p.Gauge τ c → (∀ x y, p (x * y) = p x + p y) → p.WeakLaw τ

alias Price.Gauge.weakLaw := UpgradeAPI.weakLaw

class GaugeAPI : Prop where
  separate : ∀ {X K} [Field K] [Nonempty X] {τ} {c} {p : Price X K},
    p.Gauge τ c → ∀ {x y : Test X K}, x ≠ 0 → y ≠ 0 → ∀ {d : ℝ},
    (∀ n : ℕ, p (x ^ n) + ↑(n * d : ℝ) ≤ p (y ^ n)) →
    ∃ q : Price X K, q.WeakLaw τ ∧ q.Gauge τ c ∧ q.Inherits p ∧ q x + ↑d ≤ q y
  /-- Convenience: attain upper asymptotic rate of given gauge
  (with equality if subadditive) on one arbitrary test. -/
  attain : ∀ {X K} [Field K] [Nonempty X] {τ} {c} {p : Price X K},
    p.Gauge τ c → ∀ (x : Test X K),

    ∃ q : Price X K, q.WeakLaw τ ∧ q.Gauge τ c ∧ q.Inherits p ∧
      ∀ r : ℝ, q x < ↑r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p (x ^ n) < ↑(n * r : ℝ)

alias Price.Gauge.separate := GaugeAPI.separate
alias Price.Gauge.attain := GaugeAPI.attain

end OAI.NumberTheory.Langlands.Tensor
