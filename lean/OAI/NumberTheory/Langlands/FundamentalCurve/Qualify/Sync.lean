module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight

/-!
# Synchronization condition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G] {P : PrimePlaces R}

/-- Scalar clock condition and uniform thin-window alignment. -/
structure Sync (D : R.wires.SubRightAct (TimeGroup G))
    (γ : ReturnGerm P) (θ : TimeGroup G) : Prop where
  clock : θ.1 = Multiplicative.ofAdd γ.time
  sync (A : R.N) (Y) : Member D A Y → ∀ ε > (0:ℝ), ∃ c > 0, ∀ z d,
    0 < d → d ≤ c * scale z →
      dist (γ.bar (R.ofN A) d (fun _ => turn D A z Y))
        (γ.bar (R.ofN A) d (fun n => turn D A (z * θ⁻¹ * tauBack n) Y))
        ≤ d * ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
