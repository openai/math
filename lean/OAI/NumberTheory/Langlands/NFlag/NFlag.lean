module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Natural-score flags and their pairings

Paper 4 uses empirical finite flags. After score rounding,
it is particularly convenient to work with closed upper levels indexed by
`ℕ`. This file: interface for such flags. We don't need lattice completeness.

All metrics and integrals hereafter are **un-normalized** unless specified.
We need only rank differences; equivalently, rank shifted to take value zero
at the least element. Thus no normalization assumption.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Flag with scores in `[0,n]`. -/
structure NFlag (n : ℕ) (L : Type*) [PartialOrder L] [BoundedOrder L] where
  ge : ℕ → L
  anti : Antitone ge
  at_zero : ge 0 = ⊤
  at_end : ge (n + 1) = ⊥

namespace NFlag

open Finset

variable {n m : ℕ} {L : Type*}

section
variable [PartialOrder L] [BoundedOrder L]

attribute [simp] at_zero at_end

theorem ge_eq_bot (F : NFlag n L) {i : ℕ} (h : n < i) : F.ge i = ⊥ :=
  bot_unique (le_trans (F.anti h) F.at_end.le)

variable {M : Type*} [PartialOrder M] [BoundedOrder M]

def map (F : NFlag n L) (f : L → M) (mono_f : Monotone f)
    (htop : f ⊤ = ⊤) (hbot : f ⊥ = ⊥) : NFlag n M where
  ge i := f (F.ge i)
  anti := mono_f.comp_antitone F.anti
  at_zero := by simp [htop]
  at_end := by simp [hbot]

end

variable [Lattice L] [BoundedOrder L] [Ranked L]
  (F : NFlag n L) (G : NFlag m L)

/-- Rank normalized at bottom. -/
def mass (x : L) : ℝ := rk x - rk (⊥ : L)

/-- Trace, unnormalized mean. -/
def tr : ℝ := ∑ i ∈ range n, mass (F.ge (i + 1))

/-- Trace on a cut. -/
def slice (x : L) : ℝ := ∑ i ∈ range n, mass (F.ge (i + 1) ⊓ x)

/-- Pairing. -/
def dot : ℝ := ∑ j ∈ range m, F.slice (G.ge (j + 1))

def energy : ℝ := F.dot F

/-- Unnormalized squared distance. -/
def cost : ℝ := F.energy + G.energy - 2 * F.dot G

/-- Unnormalized distance. -/
def d2 : ℝ := Real.sqrt (F.cost G)

/-- Joint cell masses (scores exactly `i` and `j`). -/
def cell (i j : ℕ) : ℝ :=
  (mass (F.ge i ⊓ G.ge j) - mass (F.ge (i+1) ⊓ G.ge j)) -
    (mass (F.ge i ⊓ G.ge (j+1)) - mass (F.ge (i+1) ⊓ G.ge (j+1)))

/-- Integration against the joint law. -/
def eval (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (m+1), F.cell G i j * f i j

end NFlag
end OAI.NumberTheory.Langlands
