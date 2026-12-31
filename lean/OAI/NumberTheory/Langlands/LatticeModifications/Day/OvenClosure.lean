module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Oven
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.OvenProof
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.LoomClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LeaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Thermal
import OAI.NumberTheory.Langlands.LatticeModifications.Day.BroadcastDay
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BroadcastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.EncoreDay

/-! Day deployment of the bonfire. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open Sponge _root_.Filter
open ArithmeticShtukas
open scoped AG.Concrete Concrete

public theorem ovenPress [DayKit] [Reamp.{0}] :
    ∀ᶠ T in Day.daytime, OvenPress T.W T.d := by
  filter_upwards [press, Solo.thermal, stage_booking, broadcastHigh,
    Day.eventually_r Closure.broadcasts] with T pr th en bc cov
  have := loom
  suffices k : Kindling T.W T.d (Iris.broadcast T.S T.c).highGear from
    fun { _ _ _ _ _ _ _ _ _ _ } scene bond rainbow =>
      oven_press pr k (cov T.c T.r.flowsInto_citrus T.S).highGear scene bond rainbow
  intro P
  obtain ⟨h,sx,w⟩ := en P.p P.strong P.e P.l
  exact ⟨h,sx,w.encore,bc P.p P.strong P.e P.l h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
