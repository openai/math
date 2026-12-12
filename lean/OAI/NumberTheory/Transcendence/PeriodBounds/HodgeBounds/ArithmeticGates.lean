module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CoefficientDescent

/-!
# ArithmeticGates of arithmetic gates

Interface for *Arithmetic estimates* H and K and *p-adic Schanuel*. A book at fixed scale, for use
in coordinating the certificates.

* Infrastructure before scale: Tent t on V.
* Parameters: k scale; D format constant (natural); budget (height);
  N overhead (natural > 0); fixed list of rational places (usually empty).
* A book has a common root denominator and an LoopData (arithmetic gate)
  for each title (slot). Listen against uniform cost N.
* `HodgeEstimate`: the book also has a common coefficient budget,
  charged on any sufficiently inclusive number field.
* `ControlledLayouts`: can play any list of requests. Each troupe can be
  chosen independently, e.g. in §10 an arbitrary single block for
  each occurrence of a seed; in H all blocks (one gate).
* The Encore parameter is to plug in other conclusions; for example
  further archimedean guarantees, for calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison Puiseux CompositeHeights

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}

/-- Encore formula parameters:
k, D, N; l index and e denominator implicit; m : one LoopData.
Gauge uniform cost with N. -/
abbrev Encore (t : Tent V) (I : Type) :=
  ℝ → ℕ → ℕ → ∀ {a : Hour V I} {b : TestBlocks V} {l : WindingLayout b a}
    {e : ℕ+}, l.LoopData t e → Prop

variable {J : Type} {b : J → TestBlocks V}

structure ArithmeticGates (t : Tent V) (l : ∀ j, WindingLayout (b j) a) where
  e : ℕ+
  loopData (j : J) : (l j).LoopData t e

namespace ArithmeticGates

variable {t : Tent V} {l : ∀ j, WindingLayout (b j) a} (q : ArithmeticGates t l)

def Paid {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
    (N : ℕ) (budget : ℝ) (fixed : Finset (Option Nat.Primes)) : Prop :=
  ∃ s : ℕ → GrowthBudget K (mesh q.e),
    Tariff a t φ s N budget fixed ∧ ∀ j, (q.loopData j).Split φ s

structure HodgeEstimate (E : Encore t I)
    (k : ℝ) (D N : ℕ) (budget : ℝ) (fixed : Finset (Option Nat.Primes)) : Prop where
  log : Real.log q.e ≤ N * Real.log k
  valid (j : J) : (q.loopData j).Valid
  listen : ∃ W, ∀ j {i : I} (p : a.Choice i), a.TunedIn p t.g → (q.loopData j).Listen p N W
  encore (j : J) : E k D N (q.loopData j)
  paid :
    ∃ S : Finset qbar,
      ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
        ↑S ⊆ Set.range φ → q.Paid φ N budget fixed

end ArithmeticGates

/-- Request format. Widths of cold extras unrestricted here. -/
structure Lineup (k : ℝ) (D : ℕ) (l : ∀ j, WindingLayout (b j) a) : Prop where
  length : Nat.card J ≤ D
  key (j : J) : Function.Injective (b j).key
  band (j : J) : (l j).K.len ≤ D * Real.log k

/-- The book service at one scale. -/
structure ControlledLayouts {t : Tent V} (E : Encore t I) (a : Hour V I)
    (k : ℝ) (D N : ℕ) (budget : ℝ) (fixed : Finset (Option Nat.Primes)) : Prop where
  stage : a.Anchored t.m t.g.O
  pos : 0 < N
  two : 2 ≤ k
  low : 1 ≤ budget
  play {J : Type} [Finite J] {b : J → TestBlocks V} (l : ∀ j, WindingLayout (b j) a)
    (h : Lineup k D l) :
    ∃ q : ArithmeticGates t l, q.HodgeEstimate E k D N budget fixed

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
