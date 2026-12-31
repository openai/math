module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.PrizeOrigin.Origin
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Credit

/-!
# Creator origin from payment policy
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

theorem prizeOrigin_of [Palm.ThriftLaw] [Lab.BookLaw] [SealLaw] (pay : Payor W D r c) :
    PrizeOrigin W r c D where
  origin {I U H C X d κ J V b w} _ _ _ _ _ _ _ _ _ h clear top far mode v _ lift := by
    have brief := top
    have stock := h.fair.harmonious.stock
    have fit := h.toSite.fitsX
    have mem := h.toSite.range_a
    obtain ⟨_, cr⟩ := reward_credit (P := H.pulp) pay brief h.basisX stock h.festival far
      fit clear mem mode lift
    exact cr.origin (reward_valid (P := H.pulp) pay brief stock far fit clear mem mode) v
  originY {I U H C Y d κ J V b w} _ _ _ _ _ _ _ _ _ h clear top far mode v _ lift := by
    have brief := h.toSite.briefY top
    have stock := h.fair.harmonious.stock
    have fit := h.toSite.fitsY
    have mem := h.toSite.range_a
    obtain ⟨_, cr⟩ := reward_credit (P := H.pulp) pay brief h.basisY stock h.festival far
      fit clear mem mode lift
    exact cr.origin (reward_valid (P := H.pulp) pay brief stock far fit clear mem mode) v

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
