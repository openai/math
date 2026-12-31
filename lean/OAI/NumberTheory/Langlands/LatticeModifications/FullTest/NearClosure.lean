module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Kitbox
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Whole.CM
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Primer
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Close
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Closure: Full tester technology
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission DG

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]

theorem Hall.opens (P : Bonus.Port K T) (s : ℕ → ℕ)
    (ready : Littoral.Ready P.bill.edict.toWharf P.v)
    (old : P.bill.Stocked (P.F.light s))
    (easy : ∀ {π}, (stock P π).Easy → (stock P π).Arsenal s) :
    Hall P s := by
  have := roofLaw
  have := gridLaw
  have := haveCastLaw
  have := Littoral.axle
  have := Littoral.diodeProof
  have check π : (stock P π).Check :=
    ⟨fun h => Littoral.Axle.seen (S := stock P π) ready h,
      fun h z => (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr
        (Littoral.Axle.dust (S := stock P π) ready h z),
      Littoral.Axle.cast (S := stock P π) ready⟩
  have showAt {π} (a : (stock P π).Arsenal s) : Show P s π := by
    have w : (stock P π).Whole :=
      ⟨⟨old.basic,a.toIdeal,a.spire,(check π).scans⟩,a.depot,ready,
        fun _ => inferInstanceAs (Subsingleton Unit)⟩
    exact ⟨old,a,w.detects,w.good⟩
  exact ⟨ready, Littoral.Diode.press ready, check, easy, showAt,
    fun a => (showAt a).det.surmounts a old.basic (showAt a).good.toRanked,
    fun a => (showAt a).surface⟩

omit [Serre.Available] in
theorem compact : Nonempty Stock.CompactStock := by
  exact ⟨⟨Touchdown.load, fun _ _ _ => Touchdown.mini_sub,
    fun f p _ _ => Touchdown.marker_sub f p,
    fun f s g h _ _ => Touchdown.load_here f (s.mono fun _ k =>
      Face.mem_onSlots.mpr ⟨f k,Face.slot_mem k⟩) g h⟩⟩

omit [Serre.Available] in
theorem cheap : TreatyLaw := by
  exact treaty compact.some

theorem hall (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Hall P s := by
  have := DayLaw.proved
  have := Forge.burstLaw
  have := bareHand
  have := openWater
  have := cheap
  exact Hall.opens P s ⟨h.keystone,h.dock⟩ h.prod.toStocked (fun e => TreatyLaw.easy P h e)

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
