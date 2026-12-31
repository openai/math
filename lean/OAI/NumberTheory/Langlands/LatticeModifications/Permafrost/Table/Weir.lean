module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

/-! # Sleeve cost barrier -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open Supply PIT Stereo Pair.Illum

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}]


variable (T : Table g f U)

/-- Geometry sleeve w. It need not be a pulse of this sky. -/
def toll (w : S.FanMap) (r : Qty) (z : ℚ) (Ω : Worth.Mask S) : ℝ :=
  T.area Ω * (T.rates.peak (T.w r) - T.rates.debit w.mass (T.w r) z)

def wall (x y : T.Pulse) (r : Qty) (z z' : ℚ) (Ω : Worth.Mask S) (δ : ℝ) : Prop :=
  0 < z ∧ 0 < z' ∧
  ∃ w : S.FanMap, w.Sub y.v ∧
    (∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (∀ i, γ ≤ T.rates.speed i) ∧ 1 < ((z : ℝ) - z') * γ) ∧
    (∀ h ∈ closure (Ω : Set _), w.Slides x.v h) ∧
    δ = T.toll w r z' Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
