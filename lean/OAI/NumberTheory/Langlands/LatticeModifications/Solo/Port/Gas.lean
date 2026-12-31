module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Funds

/-! # Backing a pulse at an actual or ranked station -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush Filter Moray XP

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} [W.Installed]


namespace Port

variable [Desk W]
variable {D : Daylight S} {r : Wall.Reservoir} {c : Census} (b : Port W D r c)

variable {P : Pulp W} (v : P.Viable)
variable {g : Rise P.l Unit} {M : Pantry g} {K : Set S.clock.Color} {G : Face}
  {j : ℕ} {f : S.FanMap}
  {a : ℚ} (ha : a ∈ Set.Ioo 0 (M.rate D K))
  {I : Type} {U : UFrame I} {d : Deck U}

include b v ha

lemma backing {m w} (deck : P.ActDeck G d m w) {o : P.toDonor.Opals}
    (clear : M.Clear (o := P.out) D r K P.t G j f o) :
    (P.lights P.pol o w).Backed U G a m ((P.plate P.pol).buttons w)
      (fun _ => S.clock.totalDim) :=
  ⟨_, P.funds P.pol o (deck.age v.toFits v.duty.warm)
    (clear.brilliance (b _).ignition (deck.watch (b _).warrant v.toFits) ha).lit⟩

variable [Gusts W]

lemma rankLoft {o : P.seat.Opals} (h : P.Punch D r M K G j f o) :
    P.Loft G o a (P.tariff (M.tariff P.t G f)) :=
  (h.stairs (b _) v.toFits P.pol ha).loft v.duty

lemma rankBrilliance {m} (deck : P.RankDeck G d m) {o : P.seat.Opals}
    (h : P.Punch D r M K G j f o) :
    Brilliance (P.seat.lights o I) U G a m S.clock.totalDim
      (P.tariff (M.tariff P.t G f)) :=
  (b.rankLoft v ha h).brilliance deck

lemma rankBacking {m} (deck : P.RankDeck G d m) {o : P.seat.Opals}
    (h : P.Punch D r M K G j f o) :
    (P.seat.lights o I).Backed U G a m (P.seat.dials I)
      (fun _ => S.clock.totalDim) :=
  ⟨_, P.seat.funds o (deck.age v.duty.toAwake)
    (b.rankBrilliance v ha deck h).lit⟩

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
