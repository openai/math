module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Statics
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Gallery
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ShinesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Model
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RippleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.RattleRoofClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen

/-!
# Supply of Statics and Tuning
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Reservoir
open scoped AG.Concrete Concrete

attribute [local instance]
  haveLocale Sampling.rippleAPI FieldSetup.Scope.Quake.voltageAPI screenAPI

theorem guildSound (R : Roster) : guild.Sound R := by
  exact @guild_sound R (Closure.flameAPI R)

theorem tuned (w : Piece l) : w.Tuned := by
  exact w.tuned

theorem statics :
    ∀ᶠ r in wellspring.full,
      ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
        {p : Nat.Primes} {l : S.Scope p} (w : Piece l), Statics w (w.floor r.min) := by
  filter_upwards [wellspring.fits, Closure.alights] with r fits light _ _ _ _ _ _ w
  exact gallery w fits light (guildSound _)
    Exchange.modelKit.solve (fun d fit X => Closure.shown (d.active _ _ fit) X)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
