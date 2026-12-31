module

public import OAI.NumberTheory.Langlands.RS.Integral
public import OAI.NumberTheory.Langlands.MerRegular

/-!
# Meromorphic continuation / functional equation of RS integrals
-/

@[expose] public section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.RS

variable {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K] {m : ℕ} [MeasurableSpace (MGL m K)]
  (b : Balanced) (μ : Measure (MGL m K))
  (W : MGL (b.rank m) K → ℂ) (W' : MGL m K → ℂ)
  (Φ Φhat : (Fin m → K) → ℂ)

/-- The integral converges absolutely and agrees with `I` for Re s sufficiently large. -/
def IsIntegral (I : Mer) : Prop :=
  ∀ᶠ s in comap Complex.re atTop,
    Integrable (bFn b W W' Φ s) μ ∧ I ∈ Mer.Reg s ∧ I s = bIntegral b μ W W' Φ s

/-- Integral and dual integral with prescribed functional equation factor `γ`.
Any sign is included in `γ`. -/
def IsFEPair (γ I : Mer) : Prop :=
  IsIntegral b μ W W' Φ I ∧
  IsIntegral b μ (tilde W) (tilde W') Φhat (Mer.reflect 1 (γ * I))

/-- Existence of a continuation with prescribed functional equation factor `γ`.
Any sign is included in `γ`. -/
def HasFE (γ : Mer) : Prop :=
  ∃ I, IsFEPair b μ W W' Φ Φhat γ I

variable {b μ W W' Φ} {I I' : Mer}

theorem IsIntegral.unique (h : IsIntegral b μ W W' Φ I) (h' : IsIntegral b μ W W' Φ I') :
    I = I' :=
  Mer.ext_right ((h.and h').mono fun _ hh => hh.1.2.2.trans hh.2.2.2.symm)

end OAI.NumberTheory.Langlands.RS
