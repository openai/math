module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Binary
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison

/-!
# Actual orbit estimate

*Arithmetic estimates* §6. A weak abstract form of Hodge
comparison suffices (for applicability and lexical anchors, see
other statements).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix MarkedSystems SchwarzBounds _root_.Topology

attribute [local instance] binary

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]

/-- Comparison on an effective system. -/
structure Luminous [Arena.Facts] (Y : Screen H I) : Prop where
  continuous : Continuous Y.ρ
  fits : ∀ᶠ N in atTop, Y.Fits N
  effective : ∀ᶠ x in 𝓝 H.zero, Y.F x 0 = ⊤ ∧ Y.G x = Y.F x
  compares : ∃ η, Y.Compares (ComparisonCondition.floor η)

/-- Matrix and vector certificates for Y, and for linked groups,
including its dual up to unit twists and fixed rational remarking. -/
structure LinkedOrbitBounds (k : ℕ → ℝ) (Y : ℕ → Subgroup (GL I ℚ_[2])) : Prop where
  integral (n : ℕ) : Integral (Y n)
  cert : MatrixCert atTop k Y
  linked {J : Type} [Fintype J] [DecidableEq J] {dual : Bool}
    (U : ℕ → Subgroup (GL J ℚ_[2])) (h : ∀ n, Integral (U n))
    (l : Linked atTop dual Y U) :
    MatrixCert atTop k U

def Orbit : Prop :=
  ∀ [Arena.Facts] {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (Y : Screen H I), Luminous Y →
    ∀ (s : ℕ → Slip H) (k : ℕ → ℝ), SlowCostSequence s k →
      LinkedOrbitBounds k (fun n => arithmetic Y.ρ (s n).pass)

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
