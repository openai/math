module

public import OAI.Yamabe.CountTransfer.Compatibility
public import OAI.Yamabe.Localization.CapReplacementDef
public import OAI.Yamabe.Localization.EquationConstructionDef
public import OAI.Yamabe.Monopole.FamilyDef

/-!
Compatible families of monopole equations along the original deformation path and on both
sides of the surgery.
-/

namespace OAI

@[expose] public noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open TorusCap

/-- A path of monopole equations compatible with the chosen cap coframes and with the
equations at surgery. -/
structure SurgeryFamily (s : CountTransfer) (g : InitialCapMatching s.toPairedFillings)
    (bE : HybridGeometry s.exterior) (bₙ : HybridGeometry (s.filling .new)) (B : ℝ) (t : ℝ → ℝ) where
  q₂ : ℝ → Equation (s.filling .old)
  fam : Equation.RegularFamily (s.rotationBundle .old).bundle q₂
  associatedEquation : ∀ z, (g.b₂ z).AssociatedEquation (s.orientation .old) (s.rotationBundle .old).bundle (q₂ z) B (t z)
  surgery : q₂ 1 = s.equation .old
  cap : ∀ z, Solder.rotate (s.capGauge .old)
    (Solder.pull (s.glue .old).right (q₂ z).solderForm) = g.capFrame z
  synth₂ : (g.b₂ 1).AssociatedEquation (s.orientation .old) (s.rotationBundle .old).bundle (s.equation .old) B (t 1)
  synthE : bE.AssociatedEquation s.exteriorOrientation s.exteriorBundle.bundle s.exteriorEquation B (t 1)
  newEquation : bₙ.AssociatedEquation (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new) B (t 1)

end Yamabe.Localization

end

end OAI
