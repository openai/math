module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.OperatorTests

/-!
# Variants on the flag rules

*Arithmetic estimates* §8. Syntax for the shielded variant of generation. Adapts FlagMinimality;
here direct inductive syntax with specified seeds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

structure FlagRules (K : IntermediateField ℚ ℂ) where
  seed : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K⸨X⸩ n → Prop

namespace FlagRules

variable {K : IntermediateField ℚ ℂ} (b : FlagRules K)

/-- Generation starting with a specified seed flag predicate (the Laurent stage). -/
inductive Grow : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K⸨X⸩ n → Prop where
  | seed {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    b.seed X F → Grow X F
  | plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {Z F G} :
    Grow X F → Grow Y G → X.IsSum Y Z → Grow Z (F.plus G)
  | comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A G} :
    Grow Y G → X.Map Y A → Function.Injective A.mulVec → Grow X (G.comap (castL A))
  | map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A F} :
    Grow X F → X.Map Y A → Function.Surjective A.mulVec → Grow Y (F.map (castL A))

/-- Generation at the center, starting with specialization from Grow. -/
inductive Settle : ∀ {n : Type} [DecidableEq n] [Fintype n], Slot 2 K n → ModuleFlag K n → Prop where
  | sp {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    Grow b X F → Settle X F.sp
  | plus {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {Z F G} :
    Settle X F → Settle Y G → X.IsSum Y Z → Settle Z (F.plus G)
  | comap {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A G} :
    Settle Y G → X.Map Y A → Function.Injective A.mulVec → Settle X (G.comap A)
  | map {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {A F} :
    Settle X F → X.Map Y A → Function.Surjective A.mulVec → Settle Y (F.map A)

def HasGraph (a : K⟦X⟧) : Prop :=
  ∃ (U : Slot 2 K Unit) (V : Slot 2 K PairIx), U.IsUnit ∧ U.IsSum U V ∧ b.Grow V (ModuleFlag.graph a)

/-- The generation results using this variant.
`double`: operation for test flag availability; thus can iterate
arbitrarily from any starting flags in this predicate. -/
structure Yield : Prop where
  allows {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    b.Grow X F → X.GenL false F
  tensor {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {F G} {Z} :
    b.Grow X F → b.Grow Y G → X.IsTensor Y Z → b.Grow Z (F.tensor G)
  shift {n : Type} [DecidableEq n] [Fintype n] {X : Slot 2 K n} {F} :
    b.Grow X F → ∀ i, b.Grow X (F.shift i)
  graph (U : Slot 2 K Unit) (u : U.IsUnit) (V) (s : U.IsSum U V)
      (a : K⟦X⟧) : b.HasGraph a → b.Grow V (ModuleFlag.graph a)
  double (U : Slot 2 K Unit) (u : U.IsUnit) (V) (s : U.IsSum U V)
      {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) :
    ∃ Z, V.IsTensor X Z ∧ Double X Z ∧
      ∀ (a : K⟦X⟧), b.HasGraph a → ∀ F, b.Grow X F → b.Grow Z ((ModuleFlag.graph a).tensor F)
  jump {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (j : ℤ) :
    b.Grow X (ModuleFlag.jump j)
  center {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) (F : ModuleFlag K n) :
    b.Settle X F ↔ X.GenK false F

end FlagRules
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
