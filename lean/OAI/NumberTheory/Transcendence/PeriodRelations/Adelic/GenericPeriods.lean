module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.HorizontalFamilies
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Analytic.Basic

/-!
# Pack capture criterion (internal interface)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Polynomial Matrix AlgebraicGeometry Filter
open scoped Topology

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Matrix equality modulo right rational invertible. -/
def SameBetti (P Q : GL n ℂ) : Prop :=
  ∃ R : GL n ℚ, Q = P * GeneralLinearGroup.map (algebraMap ℚ ℂ) R

/-- Periodicity and holomorphicity up to Betti basis. -/
structure Pack.Generic (D : Polynomial qbar) (P : Pack n) : Prop where
  ne_zero : D ≠ 0
  finite : ∃ S : Finset qbar, ∀ σ τ : qbar →+* ℂ, (∀ a ∈ S, σ a = τ a) →
    ∀ z, (D.map σ).eval z ≠ 0 → SameBetti (P σ z) (P τ z)
  analytic : ∀ (σ : qbar →+* ℂ) (z), (D.map σ).eval z ≠ 0 →
    ∃ f : ℂ → GL n ℂ, (∀ j k, AnalyticAt ℂ (fun w => (f w).val j k) z) ∧
      ∀ᶠ w in 𝓝 z, SameBetti (P σ w) (f w)
  origin :
    ∃ (X : SchFT (RatFunc qbar)) (d : ℕ)
      (e : Module.Basis n (RatFunc qbar) ((Cell.single X).HD d)),
      IsAffine X.X ∧ SmoothOfRelativeDimension d X.π ∧
      ∀ σ : RatFunc qbar →+* ℂ,
        ∃ r : (Cell.single X).Frames σ d n, r.d = e ∧
          (P (σ.comp (algebraMap qbar (RatFunc qbar))) (σ RatFunc.X)).val =
            (2 * Real.pi * Complex.I)^d • r.period.val

/-- Capture of packs, dual included. For parameter-constant packs this
already gives all endpoints by definitional invariance of the focus up
to function equality. -/
def Capture (V : PackPred) : Prop :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (D : Polynomial qbar) (P : Pack n),
    P.Generic D → ∀ᶠ t in (cofinite : Filter qbar),
      ∀ a, a ≠ 0 → V (P.focus t a) ∧ V (P.focus t a).dual

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
