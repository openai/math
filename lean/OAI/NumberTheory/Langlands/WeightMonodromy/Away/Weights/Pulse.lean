module

public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Shift
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Moment pulses

Finite combinatorial recurrence criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

open NumberField Real Filter RankMotion

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Normalized moment at a trace t. -/
def speed (σ : E →+* ℂ) (κ : ℝ) (t : 𝓞 E) : ℝ := κ * ‖σ t‖ ^ 2

variable {n d r a : ℕ} {I : Type} {V : BandID n d → Type}

/-- Through a band row, the local arithmetic rows have the common expansion. -/
def tracks (s : Shift d r) (A : Sigma V → I → Word K a)
    (i : Fin n) (v : ∀ j, V (i, j)) : Prop :=
  ∃ y : Fin r → I → Word K a, ∀ j,
    A (site v j) = ∑ h, s.a j h • (y h)

variable [Fintype I]
variable (c : Codec E K) (σ : E →+* ℂ)

/-- Arithmetic incidence condition up to precision a. -/
structure JoinAt (κ : ℝ) (h k : ℕ)
    (A B : I → Word K a) (t : 𝓞 E) : Prop where
  dot : A ⬝ᵥ B = c.red a t
  size (f : E →+* ℂ) : ‖f t‖ ≤ (k : ℝ) ^ h
  slow : |speed σ κ t| ≤ k

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable [∀ b, Fintype (V b)]

/-- A positive pulse on each row i. Each vertex has an average
incident speed, using a graph depending only on i. Combining these
averages with the signed coefficients across row i is uniformly positive. -/
def Pulse (s : Shift d r) (D κ : ℝ) (h k : ℕ)
    (A : Sigma V → I → Word K a) (T : Chart X V) : Prop :=
  ∀ i, ∃ (J : Type) (_ : Fintype J)
    (q : Sigma V → J → ℝ) (ε : ℝ) (B : J → I → Word K a) (t : Sigma V → J → 𝓞 E),
      ε ≤ ((k : ℝ) ^ 16)⁻¹ ∧
      Graph ε (n * (d + 1)) (blocks T) q ∧
      (∀ x y, q x y ≠ 0 → JoinAt c σ κ h k (A x) (B y) (t x y)) ∧
      ∀ v : ∀ j, V (i, j),
        (∑ j, s.p j * ∑ y, q (site v j) y * speed σ κ (t (site v j) y)) ∈
          Set.Icc D⁻¹ D

/-- Positive pulses incompatible with vertical tracking. Uniform finite version:
given the coefficient setting, shift and constants, we can choose

* number n of rows
* vertical tolerance ε > 0
* precision multiplier R.

Then for any sufficiently large k (scale variable), with a suitable panel request
and working at precision ⌈R log k⌉, there are no positive pulses. -/
def PulseTheorem : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [Normal ℚ E]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : Codec E K) (σ : E →+* ℂ)
    {d r : ℕ} (s : Shift d r) (I : Type) [Fintype I] (h : ℕ) {D : ℝ}, 0 < D →
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ε > 0, ∃ R > 0, ∀ᶠ k : ℕ in atTop,
      ∃ req : Need, ∀ {C : Ac.{0}} [Abel C] [Measured C] {X : C}, req.Ok C →
        len C X = 1 →
        ∀ {V : BandID n d → Type} [∀ b, Fintype (V b)] (T : Chart X V)
          (A : Sigma V → I → Word K ⌈R * log k⌉₊), Vertical ε T (tracks s A) →
          ∀ κ, ¬ Pulse c σ s D κ h k A T

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
