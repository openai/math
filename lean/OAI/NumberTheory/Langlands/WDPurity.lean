module

public import OAI.NumberTheory.Langlands.WD.Filtration
public import OAI.NumberTheory.Langlands.WDSize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Purity of Weil–Deligne pairs

Arithmetic weight; geometric weight is its negative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Weight of a Weil representation: all eigenvalues of arithmetic Frobenius
have norm q^(w/2), in the given sense of "has norm". Intended for
representations with open kernel (when it's independent of the lift). -/
def FRep.Weighs [IsAlgClosed k] (X : FRep k W) (s : Scale k) (w : ℝ) : Prop :=
  ∀ x, x ∈ X.roots (frob W) → s.hasNorm x ((q W : ℝ) ^ (w / 2))

namespace WD

/-- Purity of arithmetic weight `w`: for all integers `j`, all eigenvalues of
(chosen lift of) **arithmetic** Frobenius on monodromy grade `j` have norm
`q ^ ((w - j) / 2)` in the sense of `s`. -/
def PureFor [IsAlgClosed k] (D : WD k W) (s : Scale k) (w : ℝ) : Prop :=
  ∀ j : ℤ, (D.gr j).Weighs s (w - j)

/-- Purity of **arithmetic** weight `w` including algebraicity and testing
all complex conjugates (P7 def:pure). -/
abbrev Pure [IsAlgClosed k] (D : WD k W) (w : ℝ) : Prop :=
  D.PureFor (Scale.all k) w

/-- Purity of **arithmetic** weight `w` testing only ordinary complex
absolute value and *not* requiring algebraicity. -/
abbrev CPure (D : WD ℂ W) (w : ℝ) : Prop :=
  D.PureFor Scale.complex w

theorem pure_iff [IsAlgClosed k] (D : WD k W) (w : ℝ) :
    D.Pure w ↔ ∀ j x, x ∈ (D.gr j).roots (frob W) →
      HasAllNorm x ((q W : ℝ) ^ ((w - j) / 2)) := Iff.rfl

theorem cpure_iff (D : WD ℂ W) (w : ℝ) :
    D.CPure w ↔ ∀ j x, x ∈ (D.gr j).roots (frob W) →
      ‖x‖ = (q W : ℝ) ^ ((w - j) / 2) := Iff.rfl

theorem Pure.cpure {D : WD ℂ W} {w : ℝ} (h : D.Pure w) : D.CPure w := by
  rw [pure_iff] at h
  exact fun j x hx => (h j x hx).norm

end WD

end OAI.NumberTheory.Langlands
