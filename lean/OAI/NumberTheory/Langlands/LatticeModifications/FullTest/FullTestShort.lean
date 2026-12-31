module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.SiestaFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Keystone
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Spokes
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Accounts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.ShuttleFillerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-!
# Closure: multi-car case (only single-car wheels needed)
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T) {p : P.x.Buttons} {s : ℕ → ℕ} {d : Deck P.U}
variable (h : P.x.ShortDay P.U p s d P.F P.m)
include h

theorem shortBundle :
    (∃ e : P.Extension, e.Certified) ∧ Hall P s := by
  have := SiestaLaw.proved
  have := bareHand
  have := openWater
  have := Shuttle.Filler.wispLaw
  have := haveCastLaw
  have := haveCanvasLaw
  have prod := (SiestaLaw.sheen h).1.toProduction
  constructor
  · have z : P.Funds :=
      { kitty := fun v w r => Shuttle.Filler.WispLaw.grain h.aboard h.lamp
          v.prop.usage.toAllowed (w ▸ v.prop.width) r h.scenery.regionSeed
        stock := h.aboard.stock
        roles := h.scenery.rolesSeed.has
        balanced := h.lamp
        setup := h.setup
        card := fun swarm => Bare.Hand.bounded h.dock swarm }
    exact Bonus.Port.certified prod.valid z.solvent
  · exact Hall.opens P s ⟨h.keystone,h.dock⟩ prod.toStocked (fun e =>
      armed compact.some P e h.nonempty h.basic p s fun _ ray _ => h.deploy ray)

theorem short :
    (∃ e : P.Extension, e.Certified) ∧ (stock P free).Arsenal s ∧
    (∀ π, (stock P π).Easy → (stock P π).Arsenal s) ∧
    (∀ π, (stock P π).Arsenal s → Surface P s π) := by
  obtain ⟨b,k⟩ := shortBundle P h
  refine ⟨b,k.easy ?_,fun _ => k.easy,fun _ => k.surf⟩
  obtain ⟨l,t⟩ := h.basic.stock.has_heading
  exact ⟨⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩, l, t.leading,
    fun _ _ _ _ _ _ => trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
