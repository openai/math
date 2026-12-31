module

public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate

/-! # The gamma step and corrections -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

def psi (z : ℂ) : ℝ := (digammaℝ (1/2+z)).re

def G (b t : ℝ) : ℝ :=
  psi (b + t * Complex.I) + psi (b+1 + t * Complex.I)

def J (b : ℝ) : ℝ := G b 0 - G 0 0

def correction (t : ℝ) : ℝ :=
  (psi (1 + t * Complex.I) - psi (t * Complex.I)) / 2

def H (k : ℕ) : ℝ := rate k true

/-- Continuous with polynomial bound of degree 1. -/
structure Gentle (u : ℝ → ℝ) : Prop where
  continuous : Continuous u
  growth : ∃ C : ℝ, ∀ t : ℝ, |u t| ≤ C * (1+|t|)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
