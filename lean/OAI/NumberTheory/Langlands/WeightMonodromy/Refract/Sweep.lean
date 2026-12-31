module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Base
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank

/-!
# Reading crystalline rank: survey interface

Inputs from windows (`Accuracy`) and periods (`Setup`)
for the final rank estimates (`Estimate`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open Filter

/-- Sweep metadata at one point. Here t is minus log target radius B. -/
structure Sweep where
  J : ℕ
  m : ℕ
  t : ℝ

def Sweep.d (w : Sweep) : ℕ := 100 * w.m
def Sweep.span (w : Sweep) : ℕ := w.d / w.J

def rate (J m : ℕ) : ℝ := (J : ℝ)⁻¹ + (m : ℝ) ^ (-3/5 : ℝ)

def Sweep.adapted (w : Sweep) (H η : ℝ) : Prop :=
  100 < w.J ∧ 0 < w.m ∧ w.J ∣ 100 * w.m ∧ 0 < η ∧
  |Real.log η - w.t + (w.m : ℝ) ^ (2/5 : ℝ)| ≤ H * (w.m : ℝ) ^ (1/5 : ℝ)

variable (p : ℕ) [Fact p.Prime]

/-- Sets of measurements at sweep points and positive temperatures. -/
abbrev Survey := Sweep → ℝ → Set (Ruler (Seam p))

/-- Survey validates the rank calculus uniformly for all fitted probes for large m. -/
def Accuracy (A : Survey p) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ,
    ∀ᶠ m : ℕ in atTop, ∀ J t η, (Sweep.mk J m t).adapted H η →
      ∀ X ∈ A ⟨J, m, t⟩ η, X.Valid ((key p)^N) (C * rate J m)

variable {T : Type} [CommRing T] {e : Type} [Fintype e] [DecidableEq e]
  {r b : ℕ}

/-- Input from periods. g includes base scalars, f expands coefficients.
The matrix P has b columns and certified rank R. -/
structure Setup (g : Seam p →+* T) (f : T →+* Matrix e e (Seam p))
    (P : Matrix (Fin r) (Fin b) T) (R : ℕ) : Prop where
  basis : Nonempty e
  scalar (x : Seam p) : f (g x) = x • 1
  cert : Certificate P R (g (key p))
  size : R ≤ r

def Zmap (g : Seam p →+* T) : ℤ_[p] →+* T :=
  g.comp (algebraMap _ _)

variable {p}

/-- Uniform goal with error argument C × rate. -/
def Uniform (A : Survey p) (G : Ruler (Seam p) → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ,
    ∀ᶠ m : ℕ in atTop, ∀ J t η, (Sweep.mk J m t).adapted H η →
      ∀ X ∈ A ⟨J, m, t⟩ η, G X (C * rate J m)

/-- Quantitative conclusions of two:p:rank (Wronskian row completion separately).
Second comparison normalized here as a sum. -/
structure Estimate (A : Survey p)
    (g : Seam p →+* T) (f : T →+* Matrix e e (Seam p))
    (P : Matrix (Fin r) (Fin b) T) (R : ℕ) : Prop where
  rank : Uniform A fun X δ =>
    0 ≤ loss (X.coeffs f) P R ∧ loss (X.coeffs f) P R ≤ 2 * (R : ℝ) * δ
  average (h : R = b) {n : ℕ} (u : Fin n → ℤ_[p]) (hu : Function.Injective u) :
    Uniform A fun X δ =>
      (∀ i, 0 ≤ shortfall (X.coeffs f) P (Zmap p g (u i))) ∧
      (∑ i, shortfall (X.coeffs f) P (Zmap p g (u i))) ≤
        2 * (b : ℝ) * (b * ((r : ℝ) - b)) + 2 * (b : ℝ) * n * δ

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
