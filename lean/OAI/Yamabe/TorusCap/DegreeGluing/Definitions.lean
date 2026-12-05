module

public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorBasic
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.Cigar.TransmissionInterior
public import OAI.Yamabe.Localization.SeamBounds

namespace OAI

/-!
The exterior and cigar equations define interior gauge problems with a common
boundary action. Their product gives the transmission problem at a fixed axial label.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.DegreeGluing
open Manifolds Monopole Gauge

variable (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)]

/-- Exterior gauge equation on the sector. -/
abbrev outside : InteriorProblem traceAction :=
  collarProblem s.exteriorCollar e s.exteriorEquation

/-- Torus cap gauge equation at an axial label. -/
abbrev capAt (p : Slope) (t : TorusAngles) : InteriorProblem traceAction :=
  Cigar.capInteriorProblem p t

/-- Reference cigar configuration. -/
abbrev flatAt (p : Slope) (t : TorusAngles) : (capAt p t).Configurations :=
  Cigar.capField t

/-- Guard in exterior alone. -/
def exteriorDomain (ρ : ℝ) (t : TorusAngles) : Set (outside s e).Configurations :=
  {x | Localization.Seam.ExteriorBounds s e ρ t (configuration x)}

/-- Guard for transmission. -/
def transmissionDomain (ρ : ℝ) (p : Slope) (t : TorusAngles) :
    Set ((outside s e).Configurations × (capAt p t).Configurations) :=
  {z | Localization.Seam.TransmissionBounds s e ρ p t (configuration z.1) (configuration z.2)}

/-- Exterior data, for weak and chamber tests. -/
abbrev outsideData (ρ : ℝ) : ChamberDegree.ExteriorData :=
  ⟨outside s e, exteriorDomain s e ρ⟩

/-- Exterior and transmission hypotheses, for one sector. -/
structure CompatibleProblems (ρ : ℝ) : Prop where
  exterior_hypotheses : (outsideData s e ρ).DegreeHypotheses
  transmission (p : Slope) (t : TorusAngles) (ht : t ∈ p.labels) :
    Cigar.TransmissionData t (outside s e) (capAt p t) (flatAt p t)
      (exteriorDomain s e ρ t) (transmissionDomain s e ρ p t)

end Yamabe.TorusCap.DegreeGluing

end

end

end OAI
