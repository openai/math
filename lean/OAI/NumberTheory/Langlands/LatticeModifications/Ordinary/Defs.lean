module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Ordinary cuts: tests and units

Interface for ordinary cuts (04 supply, 05 pulses/transport).
On the dual-section side, we look for a cut of specified rank containing almost all
of each individual sample rectangle (the test). Crucially this uses *two*
different units, with unbounded ratio.

Throughout this directory we apply these definitions at **fixed design** in a
microscopic limit `U` and with **local generic** rectangles (in recession).
Tests are grouped in tiers `t n` (compact ranges).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open Filter Topology

section
variable {X : Type*} [Lattice X] [Ranked X]

/-- Individual errors bounded by `b`. -/
def Pass (s : Set X) (b : ℝ) (L : X) : Prop :=
  ∀ r ∈ s, gap r L ≤ b

/-- Tests on `s` (often finite) suffice for `t`. -/
def Forces (s t : Set X) (a b : ℝ) : Prop :=
  ∀ L, Pass s a L → Pass t b L

end

variable {I : Type*} (U : UFrame I)
variable {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]

/-- Individual errors uniformly little-o of the sample unit on compact ranges. -/
def Hits (p : I → ℝ) (t : ∀ i, ℕ → Set (X i)) (L : ∀ i, X i) : Prop :=
  ∀ n, ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, Pass (t i n) (ε * p i) (L i)

/-- Expected rank upper bound, in the larger unit `d`. -/
def Fits (d : I → ℝ) (v : ℝ) (L : ∀ i, X i) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in U.f, rk (L i) ≤ (v + ε) * d i

/-- Local validity. `Lower` supplies the matching rank lower bound. -/
structure Valid (p d : I → ℝ) (v : ℝ) (t : ∀ i, ℕ → Set (X i))
    (L : ∀ i, X i) : Prop where
  fits : Fits U d v L
  hits : Hits U p t L

variable [∀ i, OrderBot (X i)]

/-- Upper bound for lists of rectangles of bounded budget. -/
def Upper (p d : I → ℝ) (v : ℝ) (t : ∀ i, ℕ → Set (X i)) : Prop :=
  ∀ n, ∀ B > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in U.f,
    ∀ (N : ℕ) (R : Fin N → X i), (∀ j, R j ∈ t i n) → N * p i ≤ B * d i →
      rk (Finset.univ.sup R) ≤ (v + ε) * d i

/-- Matching lower bound approached by lists of bounded budget. -/
def Lower (p d : I → ℝ) (v : ℝ) (t : ∀ i, ℕ → Set (X i)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ n, ∃ B > (0 : ℝ), ∀ᶠ i in U.f,
    ∃ (N : ℕ) (R : Fin N → X i), (∀ j, R j ∈ t i n) ∧ N * p i ≤ B * d i ∧
      (v - ε) * d i ≤ rk (Finset.univ.sup R)

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
