module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Inspect
public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Goldwork
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Exhibit
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Polish
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseGoldwork
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestShort
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Keystone
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Closure: loose convention with single-car wheels
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

attribute [local instance] viaFoil DG.roofLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)
variable {p : P.x.Buttons} {s : ℕ → ℕ} {d : Deck P.U}
variable (h : P.x.ShortDay P.U p s d P.F P.m)

include h

theorem shortLL :
    Chords P ∧ ∀ π, (stock P π).Arsenal s → PairLL P s π := by
  have k := (shortBundle P h).2.festival h.setup h.scenery.regionSeed h.scenery.rolesSeed.has
  exact ⟨k.booth.chords,fun _ a => (k.exhibit a).pairLL⟩

theorem shortL {π} (a : (stock P π).Arsenal s) : PairL P s π := by
  exact ((shortLL P h).2 π a).pair

theorem shortGold {π} (a : (stock P π).Arsenal s) (x : (stock P π).Packet) :
    ∃ y : Joint P π, ∃ z, Beaten P π x z ∧ Beaten P π y.right z := by
  exact (shortBundle P h).2.gold a x

theorem shortBright (π) : (stock P π).BrightL := by
  exact ((shortBundle P h).2.lightTorch π).bright

theorem shortFinal (π)
    (pre : Sheet P.M.N Idle) {n} (X : Board P.M Idle n) {r r'}
    (ctx : BroadL P.M (stock P π).s r pre)
    (broad : ∀ v, BroadL P.M (stock P π).s r' (X.obj v))
    (fresh : ∀ v, Fresh P.U pre.box (X.obj v).box)
    (inside : ∀ v, Inside P.F (pre.tag.width + (X.obj v).tag.width))
    (pass : (stock P π).MarkedPositive X) :
    P.bill.reader.Exact (X.wl (P.bill.stamp.sheet _ * pre)) := by
  exact pass.final h.setup.stamp ctx broad fresh inside

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
