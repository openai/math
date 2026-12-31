module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Flip
import OAI.NumberTheory.Langlands.LatticeModifications.Anther.WaxLeft
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.FiligreeClosure

/-!
# Anther by daylight
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

theorem wind [DayKit] :
    ∀ᶠ t in daytime, ∀ A : Solo.Donor t.W, Anther.Wind A.out A.l t.d t.r := by
  filter_upwards [permit, port, tradeRow, solarium] with t per put mint sol A
  have good := t.W.good_o _ A.e A.strong A.l
  obtain ⟨-, po, ab⟩ := mint _ _ good
  have fuel := (put A).ignition.fuel
  have gas : Anther.Digest A.out A.l t.d t.r := Anther.digest fuel ab po
  have wax : Anther.WaxLeft A.out A.l t.d := Anther.waxLeft (per _ A.strong _ _ (put A).warrant)
  have trim : Anther.Trim A.out A.l t.d := Anther.trim (Rasp.law (sol.bright good) sol.treaty good)
  exact ⟨gas, Anther.down fuel gas wax trim, fun a => Anther.aroma gas Anther.flip a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Day
