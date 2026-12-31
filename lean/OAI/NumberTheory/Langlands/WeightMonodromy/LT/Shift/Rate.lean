module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Absence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The smooth scalar estimate

Endpoint interface after Press and before scalar analysis using Absence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open _root_.NumberField _root_.Filter Incidence.Packets Real
open scoped ContDiff

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]


variable (c : Codec E K) (R : Rows G K) (t : FinPlace ℚ → 𝓞 E)

/-- A pressing at fixed multiplicity k, plus fields realizing all levels of it cheaply. -/
structure Staff (k : ℕ) where
  bad : Set (FinPlace ℚ)
  finite : bad.Finite
  L₀ : GField
  χ : G → Fin k → K
  q : ℕ
  basis : Press R L₀ χ q
  later (B : ℝ) : ∀ᶠ T : ℝ in atTop, ∀ a n : ℕ, a ≤ n → (n:ℝ) ≤ B * T →
    ∃ L, L₀ ≤ L ∧ Allowed bad 2 T L ∧ Bridge c R χ t bad L a n

def FullWindow (μ T : ℝ) (s : Finset (FinPlace ℚ)) : Prop :=
  ∀ q, q ∈ s ↔ |log q.q - T| ≤ μ

def statistic (T : ℝ) (s : Finset (FinPlace ℚ)) (φ : ℝ → ℝ) (i j : Axis E) : ℝ :=
  ∑ q ∈ s, weight q * φ (log q.q - T) * actionRow i (t q) j

def Profile {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℝ) (φ : ℝ → ℝ → V) : Prop :=
  (∀ᶠ T in atTop, ContDiff ℝ ∞ (φ T) ∧ Function.support (φ T) ⊆ Set.Icc (-r) r) ∧
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ x, ‖iteratedDeriv j (φ T) x‖ ≤ exp (ε * T)

def ScalarRate : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : Codec E K) (R : Rows G K) [Nonempty R.ι]
    (t : FinPlace ℚ → 𝓞 E) (α C r : ℝ) (φ : ℝ → ℝ → ℝ),
    0 ≤ α → 0 < C → 0 < r →
    (∀ q, house (t q:E) ≤ C * (q.q : ℝ) ^ α) →
    (∀ k, Nonempty (Staff c R t k)) →
    Profile r φ →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in atTop, ∀ s, FullWindow (r+3) T s →
        ∀ i j, |statistic t T s (φ T) i j| ≤ exp ((α-1/2+ε)*T)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
