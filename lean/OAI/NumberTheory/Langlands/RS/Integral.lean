module

public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.DetNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Rankin–Selberg integrals for GL(n) × GL(m), n=m or n=m+1

Shared definitions in the local and global settings. Integrate over a quotient of
GL(m); measure is input.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RS

variable {K : Type} [CommRing K] {m : ℕ}

/-- Dual Whittaker function. -/
def tilde (W : MGL m K → ℂ) (g : MGL m K) : ℂ :=
  W (MGL.long m K * MGL.contragredient g)

variable [TopologicalSpace K] [UnitVol K]

/-- Equal ranks integrand. -/
def ieqFn (W W' : MGL m K → ℂ) (Φ : (Fin m → K) → ℂ)
    (s : ℂ) (g : MGL m K) : ℂ :=
  W g * W' g * Φ (MGL.lastRow g) * MGL.nu s g

/-- Adjacent ranks integrand. -/
def iadjFn (W : MGL (m+1) K → ℂ) (W' : MGL m K → ℂ)
    (s : ℂ) (g : MGL m K) : ℂ :=
  W (MGL.embedUL (Nat.le_succ m) g) * W' g * MGL.nu (s - 1/2) g

section

variable [MeasurableSpace (MGL m K)]

/-- Equal ranks integral. -/
def ieq (μ : Measure (MGL m K)) (W W' : MGL m K → ℂ)
    (Φ : (Fin m → K) → ℂ) (s : ℂ) : ℂ :=
  ∫ g, ieqFn W W' Φ s g ∂μ

/-- Adjacent ranks integral. -/
def iadj (μ : Measure (MGL m K)) (W : MGL (m+1) K → ℂ) (W' : MGL m K → ℂ)
    (s : ℂ) : ℂ :=
  ∫ g, iadjFn W W' s g ∂μ

end

/-- Index for balanced cases n=m or n=m+1. -/
inductive Balanced
  | equal
  | adj
deriving DecidableEq

/-- The first rank n determined by the case and second rank. -/
abbrev Balanced.rank (b : Balanced) (m : ℕ) : ℕ :=
  match b with
  | .equal => m
  | .adj => m + 1

/-- Integrand using the case as parameter; ignores Φ for adjacent ranks. -/
def bFn (b : Balanced) (W : MGL (b.rank m) K → ℂ) (W' : MGL m K → ℂ)
    (Φ : (Fin m → K) → ℂ) : ℂ → MGL m K → ℂ :=
  match b with
  | .equal => ieqFn W W' Φ
  | .adj => iadjFn W W'

variable [MeasurableSpace (MGL m K)]

/-- Integral using the case as parameter; ignores Φ for adjacent ranks. -/
def bIntegral (b : Balanced) (μ : Measure (MGL m K))
    (W : MGL (b.rank m) K → ℂ) (W' : MGL m K → ℂ)
    (Φ : (Fin m → K) → ℂ) (s : ℂ) : ℂ :=
  ∫ g, bFn b W W' Φ s g ∂μ

end OAI.NumberTheory.Langlands.RS
