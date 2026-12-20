module

public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open NumberField Real

variable {K : Type} [Field K]

/-- Dyadic: in the ring of integers with 2 inverted. -/
def Half (x : K) : Prop :=
  ∃ n : ℕ, ∃ y : 𝓞 K, (2:K)^n * x = y

/-- Range control dial: a readout mode over the archimedean embeddings. -/
inductive Zoom (K : Type) [Field K] where
  | wide
  | focus (σ : Arch K)

namespace Zoom

/-- Admissibility in the selected ring: integral in wide mode, dyadic in focus mode. -/
def integral (z : Zoom K) (x : K) : Prop :=
  match z with
  | wide => ∃ y : 𝓞 K, x = y
  | focus _ => Half x

def active (z : Zoom K) (τ : Arch K) : Prop :=
  match z with
  | wide => True
  | focus σ => τ = σ

/-- A small element of the ring. -/
structure Bound (z : Zoom K) (w : ℝ) (x : K) : Prop where
  integral : z.integral x
  norm (σ : Arch K) : z.active σ → ‖σ x‖ ≤ exp w

end Zoom


/-- Finite-cost expansion into bits in this mode.
`cost` is the log inverse probability allotment per bit.
The weighted sum estimate allows estimates of the form
`‖call on bit i‖ ≤ exp(const + H * cost i)` per bit, when
combining the weighted calls via the triangle inequality.

One can use the usual binary expansions in basis coordinates
(wide mode), or approximation and residuals (focus mode).
Only a finite vocabulary needs to be represented.
-/
structure Digits (z : Zoom K) (H D w : ℝ) (s : Finset K) where
  I : Type
  [finite : Fintype I]
  bit : I → K → ℤ
  bits i x : bit i x = 0 ∨ bit i x = 1
  coeff : I → K
  integral i : z.integral (coeff i)
  repr x : x ∈ s → z.Bound w x → ∑ i, coeff i * bit i x = x
  cost : I → ℝ
  nonneg i : 0 ≤ cost i
  total : ∑ i, exp (-cost i) ≤ 1
  weighted σ : z.active σ → (∑ i, ‖σ (coeff i)‖ * exp (H * cost i)) ≤ exp (D + w)

attribute [instance] Digits.finite

def Digitizes (z : Zoom K) (H D : ℝ) : Prop :=
  ∀ w s, Nonempty (Digits z H D w s)

/-- Interface: digitize in any mode. -/
def DigitSupply : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
    (∀ σ : Arch K, Digitizes (.focus σ) H D) ∧
    (∃ D' : ℝ, 1 ≤ D' ∧ Digitizes (.wide (K := K)) H D')

end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
