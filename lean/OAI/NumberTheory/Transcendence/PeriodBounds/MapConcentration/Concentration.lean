module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open MvPolynomial Filter ReturnBounds

/-- A tuple of polynomials for a rational map. -/
structure Tree (ι : Type) where
  D : ℕ
  pos : 0 < D
  f : Option ι → MvPolynomial ι ℤ
  deg : ∀ j, (f j).totalDegree ≤ D

variable {ι k : Type} [NormedField k]

/-- Linear log-coefficient bound. -/
def Tree.Light (t : Tree ι) (C : ℝ) : Prop :=
  ∀ j, CoeffBound (C * t.D) (t.f j)

/-- Multiplicity lower bound (number of **distinct** preimages in disk). -/
def Tree.Hits (t : Tree ι) (disk : Set (ι → k)) (m : ℕ) : Prop :=
  ∀ y : ι → k, (∀ j, ‖y j‖ ≤ 2) →
    ∃ x : Fin m → ι → k, Function.Injective x ∧
      ∀ l, x l ∈ disk ∧ aeval (x l) (t.f none) ≠ 0 ∧
        ∀ j, aeval (x l) (t.f (some j)) = y j * aeval (x l) (t.f none)

def Shade [Fintype ι] (a : ι → k) (ξ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ K in atTop, BallBound a ξ K →
      ∃ (t : Tree ι) (m : ℕ), 0 < m ∧
        (t.D : ℝ) ^ Nat.card ι ≤ C * K ^ (1 - ξ) * m ∧
        t.Light C ∧ t.Hits (omega a (2 * K)) m

def ComplexMapConcentration : Prop :=
  ∀ (ι : Type) [Fintype ι] (a : ι → ℂ),
    ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, Shade a ξ

def PadicMapConcentration : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ_[p] (a i)) →
    ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, Shade a ξ

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
