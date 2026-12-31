module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Pact
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PriestDay
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.HeroDay
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.WispyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.KitClosure

import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.NumberTheory.Langlands.DG.Db.Closure

/-!
# Pair Exchange: Numerical Law (P4 `pair:exchange`)

`exchange_day`: numerical law, thus applicable with all companion
results (Day convention).
`pair_exchange`: existence over prescribed field data, with joint
availability expressed using an additional predicate.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open _root_.Filter
open scoped AG.Concrete Concrete

open ArithmeticIntersections Arith Supply Solo

theorem exchange_day [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ t in Day.daytime, ∃ _pay : Payroll t.W, ExchangeLaw t.W t.r t.c t.d := by
  filter_upwards [priest, hero, payday, prize] with t issued h pay mark
  exact ⟨pay, h, mark, issued⟩

/-- Pair Exchange with prescribed `FieldSetup`.

Use `assurance` to require any additional (finite collection of)
guarantees available at Day. -/
theorem pair_exchange {k : Type} [Field k] [NumberField k]
    (S : FieldSetup k) (hd : 0 < S.clock.totalDim) :
    ∃ (_kit : DayKit) (_ra : Reamp.{0}) (_db : DG.Db.Law),
      ∀ assurance : Day → Prop, (∀ᶠ t in Day.daytime, assurance t) →
        ∃ (W : Palace S) (_ex : W.Excellent) (r : Wall.Reservoir) (D : Daylight S),
          assurance ⟨k, S, W, hd, r, D⟩ ∧
            ∃ _pay : Payroll W, ExchangeLaw W r r.citrus D := by
  obtain ⟨kit⟩ := dayKit_exists
  have ra := reamp.{0}
  have db := DG.Db.law
  exact ⟨kit, ra, db, fun _ h => Day.arrive_any (h.and exchange_day) S hd⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
