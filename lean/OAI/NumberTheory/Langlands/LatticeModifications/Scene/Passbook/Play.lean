module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vested
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reward

/-!
# Passbook replay

For switching from an ambient mint to a more literal one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook

open Lab CategoryTheory
open scoped NNRat

variable {σ : Type} {L : Lab σ} {d : Direction L} {A : Scene L}

def Vests (P P' : A.Passbook d) : Prop :=
  ∀ v, ∀ ⦃K δ⦄, P.till.Vested (P.seed.obj v) K δ →
    P'.till.Vested (P'.seed.obj v) K δ

variable [Module ℚ≥0 d.desk.E]

def Plays (P : A.Passbook d) (n : ℕ) : Prop :=
  P.till.Equipped n ∧ ∀ m, P.Flush m n

/-- Replay the same horizontal wages in a fresh paid mint. -/
structure Replay (P P' : A.Passbook d) (n : ℕ) : Prop where
  plays : P.Plays n → P'.Plays n
  vests : P.Vests P'
  issue (m) : ∀ ⦃s⦄, d.Eligible s → P.issue m s = P'.issue m s

theorem replay (P : A.Passbook d) (n : ℕ) :
    P.Replay P n :=
  ⟨id, fun _ _ _ h => h, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook
