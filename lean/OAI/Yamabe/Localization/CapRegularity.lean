module

public import OAI.Yamabe.TorusCap.Cigar.TransmissionReference
public import OAI.Yamabe.Localization.CylinderTraceTest
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar

namespace OAI

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap Gauge

/-- Proximity of the transmitted traces and cap to the model reference.
torus cap proximity in configuration space is measured after a gauge identity
on the seam. (Traces unaffected.) -/
structure NearCap (p : Slope) (φ : TorusAngles) (ε : ℝ) (u v : TangentialTrace)
    (y : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)) : Prop where
  exteriorTrace : dist u (referenceTrace φ) < ε
  capTrace : dist v (referenceTrace φ) < ε
  cap : ∃ g : SobolevGaugeGroup (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2),
    (∀ z, g ((DiskBundle.tube p).centralSlice z) = 1) ∧
      dist ((configurationAction (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)).act g y) (Cigar.capField φ) < ε

end Yamabe.Localization.Seam

end

end

end OAI
