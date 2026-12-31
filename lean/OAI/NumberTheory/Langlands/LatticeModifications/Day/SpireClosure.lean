module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Propagate
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Accrue
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RectSolver.RectSolverClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SqueezeClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PurchaseDay

/-!
# The cofinal horizontal criterion
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Day
open ArithmeticIntersections Arith Solo Supply Emission Cuisine Tide ArithmeticShtukas Choreo _root_.Filter
open scoped AG.Concrete Concrete

attribute [local instance] sprintKit Lander.printedKit

variable [DayKit] [Reamp.{0}]

section
  private theorem loom {z : Day} {P : Stay z.W} {a : z.S.QuakeShape}
      {t : Terrain P.l fun _ => a} {θ : Tune P.l a} {j : ℚ}
      {I : Type} {U : UFrame I} {d : Deck U}
      {m : (P.seat.script.theme I).Records} (v : P.Scene t θ j z.d) :
      P.Loom t θ j U d m := by
    constructor
    · intro y s h p hi Ω k u
      exact (h.accrues_iff v p.valid hi Ω k u).mp
    · intro C r b p hi Ω a
      exact b.accrues v p.valid hi a
end

theorem vouches :
    ∀ᶠ z in daytime,
      ∀ {P : Stay z.W} {a : z.S.QuakeShape} {t : Terrain P.l fun _ => a}
        {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {d : Deck U} {m r C},
        P.Scene t θ j z.d → P.Bond t θ j U d m r C → P.Vouches t θ j U d m r C := by
  filter_upwards [procurement] with z p
  intro _ _ _ _ _ _ _ _ _ _ _ v b
  exact (loom v).vouches p v b

theorem mast : ∀ᶠ z in daytime, Stay.Mast z.W z.d := by
  let := coast
  let := squeezeKS
  let := Pair.Illum.RectSolver.proved
  let := Stock.stepLaw
  filter_upwards [procurement] with z p
  let := Morning.proved z.W
  constructor
  intro P a t θ j _ _ _ _ _ _ v att rank
  exact Stay.cofi_iff (Morning.bright (W := z.W) (P.pulp t) att).inert p (loom v) v rank

end Day
end OAI.NumberTheory.Langlands.LatticeModifications
