module

public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
public import OAI.Analysis.Langlands.AngularSchwartzTransform

/-! First trace recovery data (`pres:criterion`). We absorb d into b
(thus b(p,j) is the Euler trace itself), and d/(2π) into the mass function.
Pure-point measure given by its weights, polynomial growth by summability
against an inverse power of 1+|t|. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open MeasureTheory
open scoped SchwartzMap ComplexConjugate

@[ext]
structure TraceData where
  b : Nat.Primes × ℕ+ → ℂ
  N : ℝ
  shifts : Multiset ℂ
  mass : ℝ → ℝ

namespace TraceData

open Analysis.Langlands

variable (D : TraceData)

def hat (h : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  angFT h (-x)

def primes (h : 𝓢(ℝ, ℂ)) (m : Nat.Primes × ℕ+) : ℂ :=
  primeWeight m * D.b m * hat h (primeTime m)

def digamma (h : 𝓢(ℝ, ℂ)) (μ : ℂ) (t : ℝ) : ℂ :=
  digammaℝ (1/2 + μ + Complex.I * t) * h t

def massTest (h : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  D.mass t * h t

def Formula : Prop :=
  ∀ h : 𝓢(ℝ, ℂ), (∀ t, conj (h t) = h t) → HasCompactSupport (hat h) →
    (2 * Real.pi) * ∑' t, D.massTest h t =
      -2 * (∑' m, D.primes h m).re +
        Real.log D.N * (∫ t, h t) +
        2 * (D.shifts.map (fun μ => ∫ t, digamma h μ t)).sum.re

structure Good (d : ℕ) : Prop where
  bounded : Explicit.BddCoeffs D.b
  integer : ∃ n : ℕ, D.N = n
  positive : 0 < D.N
  card : D.shifts.card = d
  re : ∀ μ ∈ D.shifts, 0 ≤ μ.re
  nonneg : ∀ t, 0 ≤ D.mass t
  tempered : ∃ k : ℕ, Summable (fun t => ‖(D.mass t : ℂ)‖ / (1 + |t|)^k)
  formula : D.Formula

/-- Side conditions ensuring all expressions used are well-defined. -/
structure Convergence : Prop where
  primes (h : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (hat h)) : Summable (D.primes h)
  digamma (h : 𝓢(ℝ, ℂ)) {μ : ℂ} (hm : μ ∈ D.shifts) : Integrable (digamma h μ)
  mass (h : 𝓢(ℝ, ℂ)) : Summable (D.massTest h)

end TraceData
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
