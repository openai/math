module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.OrderedFiltrations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.SpreadGeneration

/-!
# Operations on seed flags

The tensor of two seed flags is a seed flag, as used at *Arithmetic estimates* L19589–90.
On a common arc we can take the tensor arc system (after refinement).
Also: flags on polynomial arcs in a parameter patch (cf. Ferry on lifting);
and ordinary Hodge via constant arcs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix
open scoped LaurentSeries PowerSeries

structure SeedFlagOperations (K : IntermediateField ℚ ℂ) (liberal : Bool) : Prop where
  tensor {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {X : Slot 2 K m} {Y : Slot 2 K n} {Z : Slot 2 K (m × n)} {F G} :
    X.IsTensor Y Z → X.IsSeed liberal F → Y.IsSeed liberal G →
    Z.IsSeed liberal (F.tensor G)
  tensor_arc {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
      {D : Desk K} {S : PointedArc D} {X : Panel 2 S.J m} {Y : Panel 2 S.J n} {F G} :
    S.Allows liberal X → S.HasArcFlag X F → S.Allows liberal Y → S.HasArcFlag Y G →
    ∃ (D' : Desk K) (h : D ≤ D') (T : PointedArc D') (a : S.Amplifies T (Desk.arrow h)),
      T.Allows liberal ((X.tensor Y).pull a.g) ∧
      T.HasArcFlag ((X.tensor Y).pull a.g) (F.tensor G)
  patch {D : Desk K} {H J : Hall} {f : Hom J H} {σ : Type} [Finite σ]
      {B : Patch σ f} {g : Pass D J}
      {n : Type} [DecidableEq n] [Fintype n] {X : Panel 2 J n}
      (center : (X.pull g).Presented)
      {a F} :
    X.Sound → X.Seeded → (liberal = false → X.Presented) →
    Starts a → B.HasArcFlag g X a F →
    Slot.IsSeed liberal ⟨D, X.pull g, center⟩ F

structure HodgeFlagGeneration (K : IntermediateField ℚ ℂ) (liberal : Bool) : Prop where
  hodge {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) :
    X.IsSeed liberal (X.flag.vecScale (algebraMap _ _))
  constant_arc {n : Type} [DecidableEq n] [Fintype n] (X : Slot 2 K n) :
    ∃ (D : Desk K) (h : X.D ≤ D) (S : PointedArc D),
      S.Allows liberal ((X.on h).pull S.base) ∧
      S.HasArcFlag ((X.on h).pull S.base) (X.flag.vecScale (algebraMap _ _))

class SeedFlagLaws : Prop where
  seedFlagOperations (K : IntermediateField ℚ ℂ) [IsAlgClosed K] (liberal : Bool) :
    SeedFlagOperations K liberal

class HodgeGenerationLaws : Prop where
  hodgeFlagGeneration (K : IntermediateField ℚ ℂ) [IsAlgClosed K] (liberal : Bool) :
    HodgeFlagGeneration K liberal

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
