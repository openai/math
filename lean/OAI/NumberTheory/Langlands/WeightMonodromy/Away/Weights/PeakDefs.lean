module

public import OAI.NumberTheory.Langlands.PNT.Primes

/-!
# The moment peak argument: definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Real Filter Finset PNT

structure Signal (w : Nat.Primes → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ q, 0 ≤ w q
  upper (b : ℝ) : β < b → ∀ᶠ q in cofinite, w q ≤ exp (b * primes.L q)
  lower (b : ℝ) : b < β → ∃ᶠ T in atTop, exp (b*T) < primes.mass w (Set.Icc T (T+1))

/-- A set of incident primes at a vertex in a band. `L` = log of recurrence prime,
`t` = nominal prime scale (log). These inclusions suffice for the moment argument. -/
structure Band (L t : ℝ) (s : Finset Nat.Primes) : Prop where
  core : ∀ q, t - L < primes.L q → primes.L q ≤ t → q ∈ s
  bounds : ∀ q ∈ s, primes.L q ∈ Set.Icc (t - 2*L) (t + L)

def avg (w : Nat.Primes → ℝ) (s : Finset Nat.Primes) : ℝ :=
  (∑ q ∈ s, primes.L q * w q) / ∑ q ∈ s, primes.L q

lemma avg_nonneg {w : Nat.Primes → ℝ} (hw : ∀ q, 0 ≤ w q) (s : Finset Nat.Primes) :
    0 ≤ avg w s :=
  div_nonneg
    (sum_nonneg fun q _ => mul_nonneg (primes.L_pos q).le (hw q))
    (sum_nonneg fun q _ => (primes.L_pos q).le)

/-- Band times. -/
def timeAt (L T : ℝ) (j : ℕ) := T + L*j

/-- Relative peak at the band indexed by c. -/
structure Peak (w : Nat.Primes → ℝ) (β L ε A T z : ℝ) {d : ℕ}
    (c : Fin (d+1)) : Prop where
  pos : 0 < z
  bound : z ≤ exp ((ε-β)*T)
  upper : ∀ (j : Fin (d+1)), ∀ s, Band L (timeAt L T j) s →
    z * avg w s ≤ A * exp (β*L) ^ j.val
  lower : ∀ s, Band L (timeAt L T c) s → A⁻¹ * exp (β*L) ^ c.val ≤ z * avg w s

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
