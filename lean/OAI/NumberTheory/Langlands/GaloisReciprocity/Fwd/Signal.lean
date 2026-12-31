module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import OAI.NumberTheory.Langlands.PrimeDefs

/-!
# Complex response data

`Signal` is the local kernel scalar at a displacement (Paper 8 packet marker response),
with its proposed horizon law.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open scoped ComplexConjugate

def weightP (p : Nat.Primes) : ℝ := logPrime p / p.val

structure Signal where
  good : Set Nat.Primes
  rho : Nat.Primes → ℤ → ℂ
  μ : Measure ℂ

section Ranges

variable (U : Set Nat.Primes)

/-- Primes in a translated open log-interval. -/
def primesRange (a b : ℝ) (t : ℤ) : Set Nat.Primes :=
  {p | p ∈ U ∧ logPrime p - t ∈ Ioo a b}

theorem finite_primesRange (a b : ℝ) (t : ℤ) : (primesRange U a b t).Finite := by
  apply ((finite_lt_nat ⌈Real.exp (b + t)⌉₊).preimage Subtype.val_injective.injOn).subset
  intro p hp
  exact (Nat.lt_ceil).mpr ((Real.log_lt_iff_lt_exp (by exact_mod_cast p.prop.pos)).mp
    (sub_lt_iff_lt_add.mp hp.2.2))

def primesIn (a b : ℝ) (t : ℤ) : Finset Nat.Primes := (finite_primesRange U a b t).toFinset

@[simp] theorem mem_primesIn (a b : ℝ) (t : ℤ) (p : Nat.Primes) :
    p ∈ primesIn U a b t ↔ p ∈ U ∧ logPrime p - t ∈ Ioo a b :=
  (finite_primesRange U a b t).mem_toFinset


end Ranges

/-- We only use the density law, through integers. -/
def Horizon (U : Set Nat.Primes) : Prop :=
  ∀ a b : ℝ, a < b → Tendsto (fun t => ∑ p ∈ primesIn U a b t, weightP p) atTop (𝓝 (b - a))

namespace Signal

variable (s : Signal)

/-- Primes in a translated open log-interval. -/
def primes := primesIn s.good

@[simp] theorem mem_primes (a b : ℝ) (t : ℤ) (p : Nat.Primes) :
    p ∈ s.primes a b t ↔ p ∈ s.good ∧ logPrime p - t ∈ Ioo a b :=
  mem_primesIn ..

structure Valid : Prop where
  symmetric : ∀ p ∈ s.good, ∀ j, s.rho p (-j) = conj (s.rho p j)
  zero : ∀ p ∈ s.good, s.rho p 0 = 1
  bound : ∀ p ∈ s.good, ∀ j, ‖s.rho p j‖ ≤ 1
  prob : IsProbabilityMeasure s.μ
  support : 1 ∈ s.μ.support
  /-- Horizon law in translated intervals, formulated with bounded continuous tests. -/
  horizon (a b : ℝ) (hab : a < b) (f : ℂ → ℝ) (hf : Continuous f)
      (hb : ∃ C, ∀ z, |f z| ≤ C) :
    Tendsto (fun t : ℤ => ∑ p ∈ s.primes a b t, weightP p * f (s.rho p 1))
      atTop (𝓝 ((b - a) * ∫ z, f z ∂s.μ))

def FiniteSpectrum : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ p ∈ s.good, ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ = 1) ∧
    ∀ j : ℤ, ∑ i, u i ^ j = d * s.rho p j

end Signal
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
