module

public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.InfinitesimalAction
public import OAI.Yamabe.Monopole.DefectDefs
public import OAI.Yamabe.Clutching.ChernWeil

namespace OAI

/-!
# Statements for uniqueness and infinitesimal exactness

`Rigidity X` — uniqueness when spinor is parallel and regular.
`LinearRigidity X` — smooth linearized exactness at such a solution of a
globally calibrated equation, on a closed manifold.
-/

set_option autoImplicit false

@[expose] public section

namespace Yamabe.Localization.InitialSolution.Exact
open Manifolds Monopole
open scoped NormedInstances

venues X E
variable (X)

abbrev Rigidity : Prop :=
  ∀ (a : X → TwistedAlmostKahler E) {q : Equation X} {B C : Bundle X SpinGaugeGroup} {z z' : Configuration X},
    B.Regular ⊤ → C.Regular ⊤ → B.rotationBundle = C.rotationBundle →
    q.RegularBackground B.rotationBundle →
    B.SmoothConfig ⊤ z → C.SmoothConfig ⊤ z' →
    q.nabla B z.A z.v = 0 → q.nabla C z'.A z'.v = 0 →
    (∀ x, (a x).distRegularOrbit (q.solderForm x) (z.v x) = 0) →
    (∀ x, (a x).distRegularOrbit (q.solderForm x) (z'.v x) = 0) →
    ∃! g, B.Gauge C ⊤ g ∧ B.act C g z = z'

variable {X}

/-- A globally calibrated equation with ramp-range torsion; volume, charge.
Only the `some 1` component of charge is needed but we ask for target.
Smoothness and bundle validity included. -/
structure Calibrated (a : X → TwistedAlmostKahler E) (k : Calibration.Coefficients) (t H L : ℝ)
    (q : Equation X) (B : Bundle X SpinGaugeGroup) : Prop where
  bundle : B.Regular ⊤
  equation : q.RegularBackground B.rotationBundle
  almostKahler (x) : TwistedAlmostKahler.Valid q.solderForm.orient q.metric a x
  alpha : q.rotationConnection = TwistedAlmostKahler.conn B.rotationBundle q.solderForm a
  good : k.CalibrationConditions
  prescription (x) : q.prescription x = TwistedAlmostKahler.prescription k t H (a x) (q.solderForm x)
  low (x) : k.lowerThreshold ≤ H * (a x).q
  high (x) : H * (a x).q ≤ L
  short_bound (x) : (TwistedAlmostKahler.torsion (q.metric x) (a x)).p ≤ 0.8
  torsion_bound (x) : (TwistedAlmostKahler.torsion (q.metric x) (a x)).norm ^ 2 ≤ H * (a x).q / 8
  volume : (Riemannian.volumeMeasure q.metric).real Set.univ = 8 * Real.pi ^ 2
  target : Clutching.charge q.solderForm.orient B.adjointGaugeBundle = Clutching.target

variable (X)

/-- Under the hypotheses on `X` (closed), smooth infinitesimal exactness at any
solution as in rigidity, for globally calibrated data. -/
abbrev LinearRigidity : Prop :=
  ∀ {a : X → TwistedAlmostKahler E} {k : Calibration.Coefficients} {t H L : ℝ} {q : Equation X} {B : Bundle X SpinGaugeGroup}
    {z : Configuration X},
    Calibrated a k t H L q B →
    B.SmoothConfig ⊤ z →
    q.operator B z = 0 →
    q.nabla B z.A z.v = 0 →
    (∀ x, (a x).distRegularOrbit (q.solderForm x) (z.v x) = 0) →
    ∀ dz : Configuration X,
      B.configDifferences.SmoothSection ⊤ dz → q.linearization B z dz = 0 →
      ∃ ξ, B.gaugeAlgebraBundle.SmoothSection ⊤ ξ ∧ B.actionDerivative ξ z = dz

end Yamabe.Localization.InitialSolution.Exact

end

end OAI
