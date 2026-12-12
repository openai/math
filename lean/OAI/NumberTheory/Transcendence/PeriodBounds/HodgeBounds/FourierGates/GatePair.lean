module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTests
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GateCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Score

/-!
# Amplified expressions: prescriptions

*Arithmetic estimates* §13. Given the common input and the two lattice expressions
(through a cloud), records the amplified expressions and the two
expressions (with final projections) used to measure calls in the present
window.

This file: formulas and input conditions; `Zoom` for conclusions.
`PrescribedBranch` prescribes the degrees for the sampling covers;
`Board` the sampling schedule. `FourierAmplification` the generic
matrix-theoretic facts, in particular to record amplified gates as gates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Filter Topology

variable {ι K : Type} [Field K] {X : Reg ι}

structure Rig (K : Type) [Field K] (X : Reg ι) where
  A : ScoredGateTerm Bool K X
  D : ScoredGateTerm Bool K X
  G : Cable X
  L : ℝ

namespace Rig

variable (r : Rig K X) (a : PrescribedBranch K) (w : Board ι) (ha : FourierAmplification)

/-! ### Syntax -/

def cable : Cable (a.hub w X) :=
  (Cable.O _).tensor ((Cable.O _).tensor r.G)

abbrev inflate (p : ScoredGateTerm Bool K X) : ScoredGateTerm Bool K (a.hub w X) :=
  p.relabel (a.amp ha w)

/-- Upper baseline summand. Before projection. -/
def ceiling : ScoredGateTerm Bool K X := .leaf (1,0) r.L

def presentMask (i : ι) : Set (a.hub w X i) :=
  Prod.fst ⁻¹' present w.mid (w.m i)

def laterMask (i : ι) : Set (a.hub w X i) :=
  Prod.fst ⁻¹' later w.mid (w.m i)

def two : LatticeExpression Bool K (a.hub w X) :=
  (LatticeExpression.plain (inflate a w ha r.A)).atop (inflate a w ha r.ceiling) (laterMask a w)

/-- Syntax for U (none) and Uv (some v). -/
def wye : Option ℝ → LatticeExpression Bool K (a.hub w X)
  | none => r.two a w ha
  | some v => (r.two a w ha).atop ((inflate a w ha r.D).bump v) (presentMask a w)

/-! ### Conditions -/

def gates (p : ScoredGateTerm Bool K X) (P : Fleet Bool K X → Prop) :=
  p.All (fun a _ => P a.1)

/-- All leaves; also the identity. -/
structure Gates (P : Fleet Bool K X → Prop) : Prop where
  A : gates r.A P
  D : gates r.D P
  one : P 1

structure Guard : Prop where
  guardA : r.A.Sealed (1,0) r.L
  guardD : r.D.Sealed (1,0) r.L

/-- Conditions on both sheets and the baseline. -/
structure Form (d : EvaluationScale ι) (M : ℕ) : Prop extends r.Guard where
  bound : r.L ≤ M * d.R
  sizeA : r.A.size ≤ M
  sizeD : r.D.size ≤ M
  marksA : r.A.Marks (M * d.R)
  marksD : r.D.Marks (M * d.R)
  stage : d.Stage M r.G

variable [OperatorBounds] (F : Pod ι) (σ : K →+* ℂ)

/-- Conditions at one packet evaluation. -/
structure Focus (c : ℝ) : Prop where
  safe : ∀ᶠ i in F.b.U, r.Gates (fun g => a.Sturdy σ (F.b.t i) c (g i))
  fluid : gates r.A fun g => ∀ z, Fluid F.b.U (a.actionAt F σ g z)
  still : gates r.D fun g => ∀ z, Still (a.actionAt F σ g z)

/-! ### Semantics -/

abbrev ports (t : ι → Spin) := fun i => a.port σ (t i)

/-- Original evaluation. -/
def value (p : ScoredGateTerm Bool K X) (t : ι → Spin) : F.H X :=
  p.sem F.C (ports a σ t) r.G

/-- Amplified evaluation. -/
def pumped (p : ScoredGateTerm Bool K X) (t : ι → Spin) : F.H (a.hub w X) :=
  ScoredGateTerm.sem F.C (ports a σ t) (r.cable a w) (inflate a w ha p)

/-- The function of a (constant) phase whose samples we take the
direct sum of. -/
abbrev curve : Spin → F.H X := fun θ => r.value a F σ r.A (fun _ => θ)

/-- Inputs for the volume-call identity. -/
def optic (θ : Spin) : Optic F a w X where
  A := r.pumped a w ha F σ r.A (fun _ => θ)
  D := r.value a F σ r.D (fun _ => 1)
  G := r.G.eval F.C
  L := r.L

end Rig
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
