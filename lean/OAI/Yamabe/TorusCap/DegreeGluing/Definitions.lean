module

public import OAI.Yamabe.TorusCap.SlopeLabels
public import OAI.Yamabe.TorusCap.ChamberDegree.ExteriorBasic
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.Cigar.TransmissionInterior
public import OAI.Yamabe.Localization.SeamBounds

/-!
# Assembling the exterior and cigar problems

The DegreeGluing modules put together the inputs needed to analyze a stage,
one framed exterior bundle (sector) at a time. `CompatibleProblems` packages hypotheses
for two parts of the torus-boundary relative count:

* the exterior tests, used to relate degrees through chamber and wall
  comparisons;
* the transmission family between the matching and split problems, used
  in comparing a filling problem to an exterior test.

Here this family is used in lieu of deforming a cap response graph as
in the "boundary condition of the filling" argument of the companion
manuscript. See `OAI.Yamabe.TorusCap.Cigar.TransmissionData` for its equations.

See `OAI.Yamabe.TorusCap.DegreeGluing.Compatibility` for the main result: at fixed family index, with guard and proximity
parameters suitably chosen, any valid stage with the localization hypotheses
has `CompatibleProblems` at each of its sectors. This step prepares the analytic data;
it does not do the degree comparisons.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.DegreeGluing
open Manifolds Monopole Gauge

variable (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)]

/-- Exterior gauge equation on the sector. -/
abbrev outside : InteriorProblem traceAction :=
  collarProblem s.exteriorCollar e s.exteriorEquation

/-- TorusCap gauge equation at an axial label. -/
abbrev capAt (p : Slope) (t : TorusAngles) : InteriorProblem traceAction :=
  Cigar.capInteriorProblem p t

/-- Reference cigar configuration. -/
abbrev flatAt (p : Slope) (t : TorusAngles) : (capAt p t).Configurations :=
  Cigar.capField t

/-- Guard in exterior alone. -/
def exteriorDomain (ρ : ℝ) (t : TorusAngles) : Set (outside s e).Configurations :=
  {x | Localization.Seam.ExteriorBounds s e ρ t (configuration x)}

/-- Guard for transmission. -/
def transmissionDomain (ρ : ℝ) (p : FillingSide) (t : TorusAngles) :
    Set ((outside s e).Configurations × (capAt (s.slope p) t).Configurations) :=
  {z | Localization.Seam.TransmissionBounds s e ρ p t (configuration z.1) (configuration z.2)}

/-- Exterior data, for weak and chamber tests. -/
abbrev outsideData (ρ : ℝ) : ChamberDegree.ExteriorData :=
  ⟨outside s e, exteriorDomain s e ρ⟩

/-- Exterior and transmission hypotheses, for one sector. -/
structure CompatibleProblems (ρ : ℝ) : Prop where
  /-- Exterior problem, with its guard depending on axial parameter. -/
  exterior_hypotheses : (outsideData s e ρ).DegreeHypotheses
  /-- Transmission problem for each required label across both slopes. -/
  transmission (p : FillingSide) (t : TorusAngles) (ht : t ∈ (s.slope p).labels) :
    Cigar.TransmissionData t (outside s e) (capAt (s.slope p) t) (flatAt (s.slope p) t)
      (exteriorDomain s e ρ t) (transmissionDomain s e ρ p t)

end Yamabe.TorusCap.DegreeGluing

end

end

end OAI
