module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates

/-!
# Diophantine estimates for the approximation statements

* `Selection` gives the input to the algebraic branch lemma.
* `Balls` is the general polydisk bound.
* `Gaps` is a strengthening of the fine gap, with uniformity
  in complexity.
* `Costs`, `CoordsArch`, `CoordsPadic` package the remaining estimates
  used in building the sheets.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open Filter

/-- Selecting independent coordinates and approximate equations. -/
def SelectionAt (F : Type) [NormedField F] [CharZero F] : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → F) (i : ι), Transcendental ℚ (x i) →
    ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧
      ∃ (s : Stage), s.Dyadic ∧ StrictMono s.k ∧
        ∃ (κ : ℝ) (e : ℕ → Equations idx), Seed s x κ e

def Selection : Prop :=
  SelectionAt ℂ ∧ ∀ (p : ℕ) [Fact p.Prime], SelectionAt ℂ_[p]

/-- Bound on an entire small disk, at all degrees.
We assert it uniformly at all sufficiently large scales,
conditional just on the separation at the center. -/
def BallsAt (F : Type) [NormedField F] : Prop :=
  ∀ (σ : Type) [Fintype σ] (a : σ → F), ∀ κ ∈ Set.Ioo (0 : ℝ) 1,
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ K in atTop,
      Separates a κ K → BallBound a ξ K

def Balls : Prop :=
  BallsAt ℂ ∧ ∀ (p : ℕ) [Fact p.Prime], BallsAt ℂ_[p]

/-- Fine gap. Even allowing costs up to a fixed power.
Gives in particular all sequences of low bit size. -/
def GapsAt (F : Type) [NormedField F] [CharZero F] : Prop :=
  ∀ (σ : Type) [Fintype σ] (a : σ → F),
    ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ β ∈ Set.Ioo (1 - κ) 1,
      ∀ (ι : Type) [Fintype ι] (idx : σ → ι),
        ∃ δ > (0 : ℝ), ∀ᶠ K in atTop,
          Separates a κ K →
          RootGap a K (K ^ δ) (Real.exp (-(K ^ β))) ∧
          ValueGap idx a K (K ^ δ) (Real.exp (-(K ^ β)))

def Gaps : Prop :=
  GapsAt ℂ ∧ ∀ (p : ℕ) [Fact p.Prime], GapsAt ℂ_[p]

/-- Polynomial cost loss; pointwise, without any
irreducibility assumption. The height estimate of the paper
refers to parameters and coordinates, not good-open inverses. -/
def Costs : Prop :=
  ∀ (σ : Type) [Fintype σ] (ι : Type) [Fintype ι] (idx : σ → ι),
    ∃ d : ℕ, ∀ q : ℝ, 2 ≤ q →
      ∀ e : Equations idx, e.Bounded q → e.Costs (q ^ d)

/-- The analytic root estimate on the complex disk,
at **all** sufficiently late scales of the input. -/
def CoordsArch : Prop :=
  ∀ (σ : Type) [Fintype σ] (ι : Type) [Fintype ι] (idx : σ → ι)
      (s : Stage) (x : ι → ℂ) (κ : ℝ) (e : ℕ → Equations idx),
    Seed s x κ e →
    ∃ err : ℕ → ℝ, s.Faint err ∧
      ∀ᶠ n in atTop, CoordsComplex x (e n) (s.k n) (err n)

/-- The analytic root estimate over Cp. -/
def CoordsPadic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (σ : Type) [Fintype σ] (ι : Type) [Fintype ι] (idx : σ → ι)
        (s : Stage) (x : ι → ℂ_[p]) (κ : ℝ) (e : ℕ → Equations idx),
      Seed s x κ e →
      ∃ err : ℕ → ℝ, s.Faint err ∧
        ∀ᶠ n in atTop, CoordsFinite x (e n) (s.k n) (err n)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
