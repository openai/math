module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure

/-! # Backing at site

Activation of the credentials for horizontal prices in the order
apparatus, at an Exchange site. This just packages a consequence of
Day laws for ease of checking uses.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

open _root_.Filter Solo XP
open scoped AG.Concrete Concrete

theorem fundsX [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ {I : Type} {U : UFrame I}
      (H : Station t.W U), H.Site t.d t.r →
      ∀ p, H.Clear t.d t.r true p →
      (H.P.seat.lights p.o I).Funds U H.F H.a H.recd
        (H.P.seat.dials I) (fun _ => t.S.clock.totalDim) {H.i.card} := by
  filter_upwards [weather, Day.port] with t both k I U H h p clear
  let := both.1
  let := both.2
  have hab : H.a ∈ Set.Ioo 0 (H.salon.pantry.rate t.d H.K) :=
    ⟨h.fair.harmonious.pos, h.fair.harmonious.lt⟩
  have deck := Pulp.rankDeck h.fitsX H.nonemptyX
  exact H.P.seat.funds p.o (deck.age h.viable.duty.toAwake)
    (k.rankBrilliance h.viable hab deck clear).lit

theorem backedX [DayKit] [Reamp.{0}] :
    ∀ᶠ t in Day.daytime, ∀ {I : Type} {U : UFrame I}
      (H : Station t.W U), H.Site t.d t.r →
      ∀ p, H.Clear t.d t.r true p →
      (H.P.seat.lights p.o I).Backed U H.F H.a H.recd
        (H.P.seat.dials I) (fun _ => t.S.clock.totalDim) := by
  filter_upwards [fundsX] with t k I U H h p clear
  exact ⟨_, k H h p clear⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
