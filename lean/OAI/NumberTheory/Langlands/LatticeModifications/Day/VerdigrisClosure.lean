module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Criterion
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Negative
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Verdigris.Diagnose
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SpireClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PurchaseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding

/-!
# The cofinal horizontal criterion through raw comparison
-/

public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticIntersections Arith Solo Supply Emission Cuisine Tide ArithmeticShtukas Choreo _root_.Filter Verdigris
open scoped AG.Concrete Concrete

attribute [local instance] sprintKit Lander.printedKit

variable [DayKit] [Reamp.{0}]

theorem verdigris : ∀ᶠ z in daytime, VerdigrisLaw z.W z.d := by
  let := Stock.stepLaw
  filter_upwards [mast, vouches, procurement] with z law v p
  let := Morning.proved z.W
  refine ⟨assayLaw p, ?_⟩
  intro P J C a t θ j I U d m n r c
  apply c.diagnose p (assayLaw p) law (fun b => v c.scene b)
  intro Z s b x y high Ω
  let e : Pair.Echo U P.playing.W := ⟨P.playing.scale, Stock.step U _ _⟩
  have inert : P.playing.W.Inert :=
    (Morning.bright (W := z.W) (P.pulp t) c.seat).inert
  exact ⟨_, (Pair.Illum.Pearl.sync b.ready inert b.good e x y high Ω).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
