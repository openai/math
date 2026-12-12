module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Scale
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Dichotomy on given scales

`Crisp` is the (eventual) property in *Arithmetic estimates*,
`Avoids` that in *p-adic Schanuel*.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open MvPolynomial Filter Real

abbrev subStage (s : Stage) (f : ℕ → ℕ) (hf : StrictMono f) : Stage :=
  s.reindex f hf.tendsto_atTop

section

variable {σ F : Type} [NormedField F] (s : Stage) (a : σ → F)

/-- The lower bound with a fixed exponent along the sequence. -/
def Crisp : Prop :=
  ∃ κ > (0 : ℝ), ∀ᶠ n in atTop, Separates a κ (s.k n)

/-- The avoidance condition. -/
def Avoids : Prop :=
  ∀ (f : ℕ → ℕ) (hf : StrictMono f) (P : ℕ → MvPolynomial σ ℤ),
    (∀ j, P j ≠ 0) → (subStage s f hf).Little (fun j => weight (P j)) →
    ∃ δ > (0 : ℝ), ∀ᶠ j in atTop,
      exp (-(s.k (f j) ^ (1 - δ))) < ‖aeval a (P j)‖

/-- An approximate relation. -/
structure Haze (P : ℕ → MvPolynomial σ ℤ) : Prop where
  nz (n : ℕ) : P n ≠ 0
  little : s.Little (fun n => weight (P n))
  faint : s.Faint (fun n => aeval a (P n))

def Violation (κ K : ℝ) (Q : MvPolynomial σ ℤ) : Prop :=
  Q ≠ 0 ∧ SizeBound (K ^ κ) Q ∧ ‖aeval a Q‖ ≤ exp (-(K ^ (1 - κ)))

structure DichotomyAt [CharZero F] : Prop where
  iff_avoids : Crisp s a ↔ Avoids s a
  uniform : Crisp s a →
    ∃ κ ∈ Set.Ioo (0 : ℝ) 1, (∀ᶠ n in atTop, Separates a κ (s.k n)) ∧
      ∀ (P : ℕ → MvPolynomial σ ℤ), (∀ n, P n ≠ 0) → s.Little (fun n => weight (P n)) →
        ∀ᶠ n in atTop, exp (-(s.k n ^ (1 - κ))) < ‖aeval a (P n)‖
  extract : ¬ Crisp s a →
    ∃ (f : ℕ → ℕ) (hf : StrictMono f), StrictMono (s.k ∘ f) ∧
      ∃ P, Haze (subStage s f hf) a P ∧ ∀ j : ℕ, Violation a (1 / (j + 1)) (s.k (f j)) (P j)
  converse {P} : Haze s a P → ∀ κ > (0 : ℝ), ∀ᶠ n in atTop, Violation a κ (s.k n) (P n)
  ai : Crisp s a → AlgebraicIndependent (algebraicClosure ℚ F) a

end

structure Dichotomy : Prop where
  arch {σ : Type} [Finite σ] (s : Stage) (a : σ → ℂ) : DichotomyAt s a
  padic {σ : Type} [Finite σ] (p : ℕ) [Fact p.Prime] (s : Stage) (a : σ → ℂ_[p]) :
    DichotomyAt s a

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
