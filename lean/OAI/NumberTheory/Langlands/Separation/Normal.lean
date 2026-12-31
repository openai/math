module

public import OAI.NumberTheory.Langlands.SeparatingFlags
public import OAI.NumberTheory.Langlands.Separation.Meso
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Gaussian flags interface

Finite form with bounded flags and approximate laws/movements/additivity.
The auxiliary rank need not be one; distances & laws use probability units.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.Langlands.Separation

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]

/-- A family for prescribed slot length L, on a common auxiliary E. -/
abbrev WordFamily (L : ℕ) (E : C) := ∀ n, WordScore L n E

variable {L : ℕ} {E : C}

def front (F : WordFamily L E) (n m : ℕ) : WordScore L (n+m) E :=
  (F n).tile ((wordsAdd L n m).trans (Equiv.prodComm _ _))

def back (F : WordFamily L E) (n m : ℕ) : WordScore L (n+m) E :=
  (F m).tile (wordsAdd L n m)

variable [QLinear C]

structure GoodFlags (N : ℕ) (ε : ℝ) (s : ∀ n, Finset (Gate L n))
    (F : WordFamily L E) : Prop where
  bounded : ∀ n, (F n).Bounded
  law : ∀ n ≤ N, levyProkhorovDist (F n).nlaw (gaussianReal 0 n) ≤ ε
  moment : ∀ n ≤ N, |(F n).nd2 0 ^ 2 - n| ≤ ε
  motion : ∀ n ≤ N, ∀ g ∈ s n, (F n).nd2 (g.act (F n)) ≤ ε
  pair : ∀ n m, n + m ≤ N →
    levyProkhorovDist ((front F n m).npairLaw (back F n m))
      ((gaussianReal 0 n).prod (gaussianReal 0 m)) ≤ ε
  add : ∀ n m, n + m ≤ N →
    (front F n m + back F n m).nd2 (F (n+m)) ≤ ε

def NormalAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (N t L : ℕ) (ε : ℝ) : Prop :=
  ∀ s : ∀ n, Finset (Gate L n), (∀ n, (s n).card ≤ t) →
    ∃ E : C, ∃ F : WordFamily L E, 0 < len C E ∧ GoodFlags N ε s F

def UniformNormal (P : ClassPred) : Prop :=
  ∀ N t, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → NormalAt C N t L ε

universe u

/-- Gaussian flags theorem to prove. Uniformity over all separating categories.
Also allows a class of categories satisfying just a mesoscopic hypothesis. -/
def NormalAPI : Prop :=
  UniformNormal.{u} (fun C => Separating C) ∧
  ∀ P : ClassPred.{u}, UniformMeso P → UniformNormal P

end OAI.NumberTheory.Langlands.Separation
