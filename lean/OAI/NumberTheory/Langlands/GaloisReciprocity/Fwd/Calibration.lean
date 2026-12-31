module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap

/-!
# Input to sector extraction

Upstream calibration produces exact pair moments and empirical accuracy
on every aperture. Countably many coordinates are used.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}

open scoped ComplexConjugate

/-- Space of trial readings. -/
abbrev Trial := ℕ → ℂ

/-- Empirical inner product. -/
def empirical (n : ℕ) (x y : Trial) : ℂ :=
  (∑ i ∈ Finset.range n, conj (x i) * y i) / n

structure SlotTape.Calibrated (t : SlotTape R L Trial) (P : PrimePlaces R)
    (s : Signal) : Prop where
  moment {p j B C r} : t.Reads s.good p j B C r → ∀ i,
    (∫ xy, conj (xy.1 i) * xy.2 i ∂(t.lensPair P p r B C).law) = s.rho p j
  accurate (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∀ p j B C r, t.Reads s.good p j B C r →
    (t.lensPair P p r B C).law.real {xy | ε < ‖empirical n xy.1 xy.2 - s.rho p j‖} ≤ ε

/-- Calibrated input. Use with `s.Valid` and `s.FiniteSpectrum`. -/
def HasInput (P : PrimePlaces R) (s : Signal) : Prop :=
  ∃ (L : ℝ) (q : Probe L) (T : ℕ → SlotTape R L Trial) (σ : Measure Trial),
    SlotTower P s.good T σ ∧
    q.Valid ∧ (∀ n, (T n).UniformCheap σ q) ∧
    (∀ i, ∫ x, ‖x i‖ ^ 2 ∂σ = 1) ∧
    ∀ n, (T n).Calibrated P s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
