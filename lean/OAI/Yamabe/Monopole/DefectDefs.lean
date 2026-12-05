module

public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.KineticEnergyDef
public import OAI.Yamabe.Monopole.SpinCorrectionDef
public import OAI.Yamabe.Monopole.CurvaturePrescriptionDef
public import OAI.Yamabe.Monopole.OrbitDistancesDef
public import OAI.Yamabe.Monopole.CalibrationProjection
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation

namespace OAI

/-!
# Defect estimate statement
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Monopole.Defect
open Manifolds Topology Filter
open scoped NormedInstances

section
variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- Any of three error bounds suffices on the RHS of the primary estimate. -/
def Error (C K t n d err : ℝ) : Prop :=
  C ≤ err ∨
  (n ≤ K⁻¹ ∧ Real.exp (-t) * d ^ 2 ≤ err) ∨
  (d ≤ K⁻¹ ∧ 0 ≤ err)

/-- Pointwise estimates; J₁,J₂ signed with currents entering the upper
bound with + exterior derivative. -/
structure AtPoint (C K t : ℝ) (a : X → TwistedAlmostKahler E)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (J₁ J₂ : Form X ℝ 3) (x : X) : Prop where
  smooth₁ : ((1 : VectorBundle X ℝ).forms 3).SmoothSectionAt ⊤ J₁ x
  smooth₂ : ((1 : VectorBundle X ℝ).forms 3).SmoothSectionAt ⊤ J₂ x
  norm₁ : q.solderForm.altNorm J₁ x ≤ C * Real.sqrt (q.kineticDensity B z x)
  norm₂ : q.solderForm.altNorm J₂ x ≤ C * Real.sqrt (q.kineticDensity B z x)
  primary (err : ℝ)
      (he : Error C K t (TwistedAlmostKahler.torsion (q.metric x) (a x)).norm
        ((a x).distRegularOrbit (q.solderForm x) (z.v x)) err) :
    K⁻¹ * (q.kineticDensity B z x + ((a x).distCalibratedOrbits (q.solderForm x) (z.v x)) ^ 2) +
        ‖DualityComponents.partB (q.Fplus B z.A x)‖ ^ 2 ≤
      1 + q.solderForm.topScalar (exteriorDerivative J₁) x + C * ‖q.operator B z x‖ ^ 2 + err
  secondary (h : q.operator B z x = 0) :
    ‖DualityComponents.partH (q.Fplus B z.A x)‖ ^ 2 ≤
      2 + q.solderForm.topScalar (exteriorDerivative J₂) x +
        C * (q.kineticDensity B z x + ((a x).distRegularOrbit (q.solderForm x) (z.v x)) ^ 2)

end

/-- Estimate constant C works uniformly (K := k.estimateConstant L in primary and
error). `L` is an upper bound on the weight `H * (a x).q`; `M` an upper
bound on spinor norm. Ramp torsion bounds required where estimate used.

The equation `q` and configuration `z` are globally smooth; the twisted almost-Kähler data
may be merely local. Currents are smooth wherever hypotheses met. -/
def Estimates (k : Calibration.Coefficients) (L M C : ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Space X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Model X E] [RegularModel X ⊤]
    (t H : ℝ) (a : X → TwistedAlmostKahler E)
    {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X},
    B.Regular ⊤ → q.RegularBackground B.rotationBundle → B.SmoothConfig ⊤ z →
    ∃ J₁ J₂ : Form X ℝ 3, ∀ x,
      TwistedAlmostKahler.Valid q.solderForm.orient q.metric a x →
      q.rotationConnection =ᶠ[𝓝 x] TwistedAlmostKahler.conn B.rotationBundle q.solderForm a →
      q.prescription x = TwistedAlmostKahler.prescription k t H (a x) (q.solderForm x) →
      k.lowerThreshold ≤ H * (a x).q →
      H * (a x).q ≤ L →
      (TwistedAlmostKahler.torsion (q.metric x) (a x)).p ≤ 0.8 →
      (TwistedAlmostKahler.torsion (q.metric x) (a x)).norm ^ 2 ≤ H * (a x).q / 8 →
      ‖z.v x‖ ≤ M →
      AtPoint C (k.estimateConstant L) t a q B z J₁ J₂ x

end Yamabe.Monopole.Defect

end

end OAI
