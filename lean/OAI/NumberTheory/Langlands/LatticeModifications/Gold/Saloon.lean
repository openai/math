module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Centered

/-! # Centered salary service -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Mandate Wall Supply PIT

def Saloon : Prop :=
  ∀ ⦃F : Type⦄ [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    {I : Type} {M : Machine I} [Serre.Available.{0}]
    {r : Cab M P} {c : Census} {j : Jubilee P} {a : Staff M},
    j.Wages r c a →
    ∀ {Λ : Type} [Lattice Λ] [Ranked Λ] [BT Λ]
      {b m} {price : (P.s.Pair → ℝ) → Λ},
      Salary (j.Q r) b m price → Centered (salary j.Ω price)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
