module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Credit

/-!
# Stationary Prize from the Payor
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale]
  (W : Palace S) [W.Installed] [Payroll W]
  (r : Reservoir) (c : Census) (D : Daylight S)

variable {W r c D}

theorem prize_of [Solo.Desk W] [Palm.ThriftLaw] (pay : Payor W D r c) : Prize W r c D where
  top {I U H} h := by
    have g := h.gate_side true
    have ord := g.valid.ordinary
    obtain ⟨_, _, cut, _, acc⟩ :=
      (pay.port H.p.toDonor).ignition.fuel.issuer ord 0
    exact ⟨_, _, h.viable, (h.rank_side true).toOnDeck.sub, ord, g.slots, g.pins,
      cut, cut.fits, acc⟩
  receipt h top far := pay.receipt top far h.fitsX
  maker {I U H C X d κ J V b w} _ _ _ _ _ _ _ _ _ premium clear top far mode v :=
    reward_maker (P := H.pulp) pay top premium.basisX premium.fair.harmonious.stock
      premium.festival far premium.toSite.fitsX clear premium.toSite.range_a mode v
  receiptY h top far := pay.receipt (h.briefY top) far h.fitsY
  makerY {I U H C Y d κ J V b w} _ _ _ _ _ _ _ _ _ fares clear top far mode v :=
    reward_maker (P := H.pulp) pay (fares.toSite.briefY top) fares.basisY fares.fair.harmonious.stock
      fares.festival far fares.toSite.fitsY clear fares.toSite.range_a mode v

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
