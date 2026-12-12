module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.JobBounds
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ExpressionTests
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Shipping guarantee

Common-input approximation in *Arithmetic estimates* §13.1.

Choose format bound N and tolerance ε; get uniform parameters M,
w (positive width), D. At every stamped job we have a shipment
on a common enlargement, including:

* liftWitness (so the whole ApproximationWitness guarantee: syntax counts, baseline
  semantics, marks, strip, etc., including literal guards, explicit
  coefficient and arch dilations, rapid tails for endpoints);
* phase views through packets: accuracy in signal units,
  continuity including phase limits, PP hypotheses satisfied;
* reference even has gate inputs that are just permutations;
* arches throughout the room, Newton coefficient and growth budgets.

This manifest is issued for ANY liftWitness on that job. Thus also
for the ones used with the window method. We provide liftWitness
existence even without the stamp on the pair of operands:
only need format at N (`LiftConstruction`).

See credits in Room, ApproximationWitness, LiftConstruction, ExpressionTests etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Puiseux
open scoped Matrix.Norms.L2Operator

variable {K : Type} [Field K]

/-- Reading the bound even as log-positive and both
directions' evaluated determinants. -/
structure Room.Amplifier (p : Port Bool K .arch) (c : ℝ)
    {X : Type} [Fintype X] [DecidableEq X] (g : Air Bool K X) : Prop where
  hol (x y) :
    DifferentiableAt ℂ (fun z => (evalM p.σ z g.val) x y) p.z
  bound : Real.posLog ‖p.evalM g.val‖ ≤ c
  det : ‖(p.evalM g.val).det‖ = 1
  inverse : p.evalM g.val * p.evalM (g⁻¹).val = 1

/-- PP input. For a sheet instantiating `w` with no final
projections, all hypotheses of FormulaTests in cloud evaluation,
also pointwise everywhere (not just eventually). -/
structure Rig.Listed [OperatorBounds] {Y : Reg ℕ}
    (r : Rig K Y) (a : PrescribedBranch K) (d : EvaluationScale ℕ)
    (F : Pod ℕ) (σ : K →+* ℂ) (u : ScoredGateTerm Bool K Y) (t : ℕ → Spin) : Prop where
  clean : (LatticeExpression.plain u).Clean F.C (Rig.ports a σ t) (fun x => Real.exp x) r.G d
  free (i) : (LatticeExpression.plain u).Gates fun g => (a.port σ (t i)).Free (g i)
  eq : (LatticeExpression.plain u).sem F.C (Rig.ports a σ t) r.G = (r.value a F σ u t).val

/-- Use with Capsule at the same parameters. -/
structure Job.Manifest [NumberField K] (j : Job K)
    {k : ℝ} (hk : 2 ≤ k) (n L M : ℕ)
    (R : Room K) (mode : ℕ → ℕ) (s : ℕ → GrowthBudget K j.e)
    {Z : Reg ℕ} (r : Rig K (j.X.prod Z)) : Prop where
  reference : Rig.gates r.D fun g => ∀ i, ∃ e, g i = glPerm _ e
  carries (i) : r.Gates fun g => ((s i).dilate (2^M)).Carries (g i)
  fits (i) : r.Gates fun g => R.Fits j.d (mode i) (2^M) (g i)
  fluid [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) : F.Check → σ ∈ R.P →
    Fluid F.b.U (r.value j.toPrescribedBranch F σ r.A) ∧
    Still (r.value j.toPrescribedBranch F σ r.D)

  listed [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) (t : ℕ → Spin) : F.Check → σ ∈ R.P →
    r.Listed j.toPrescribedBranch (stage hk n L) F σ r.A t ∧
    r.Listed j.toPrescribedBranch (stage hk n L) F σ r.D t

/-- The manifest guarantee for any liftWitness; also explicit
readings for rooms. -/
structure GateEvaluationLaws : Prop where
  manifests {K : Type} [Field K] [NumberField K] {j : Job K} {k} {hk : 2 ≤ k}
    {n L N M w D ε R mode s} {Z : Reg ℕ} {r : Rig K (j.X.prod Z)} :
    j.Stamp k n N R mode s →
    j.Capsule hk n L N M w D ε r →
    j.Manifest hk n L M R mode s r
  angles {K : Type} [Field K] {a : PrescribedBranch K} {R : Room K} {σ : K →+* ℂ} (θ : Spin) :
    R.Includes a → σ ∈ R.P → R.Here a.d (a.port σ θ)
  read {K : Type} [Field K] {R : Room K} {d D c p}
      {X : Type} [Fintype X] [DecidableEq X] {g : Air Bool K X} :
    R.Fits d D c g → R.Here d p →
      Room.Amplifier p (c * R.cost d D p) g ∧
      Room.Amplifier p (c * R.cost d D p) (g⁻¹)

/-- *Arithmetic estimates* §13.1: common-input approximation and manifest. -/
def InputApproximationLaws : Prop := OperatorBounds ∧ LiftConstruction ∧ GateEvaluationLaws

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
