module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# Expressions in a cover with a candidate return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw _root_.MeasureTheory

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G]
variable (D : R.wires.SubRightAct (TimeGroup G))

inductive Leaf (A : R.N) (H : Type) [TopologicalSpace H] [MeasurableSpace H] where
 | fixed (X : (R.ofN A).Cut)
 | jet (Y : (R.ofN A).Cut) (h : Member D A Y)
 | step (g : Profile H)

abbrev SeedExpr (A : R.N) := LatExpr (Leaf D A Unit)
variable [TopologicalSpace G] [MeasurableSpace G]

abbrev Expr (A : R.N) := LatExpr (Leaf D A G)

/-- Data for locally evaluating expressions with cover coefficients. -/
structure Sight (P : PrimePlaces R) (D : R.wires.SubRightAct (TimeGroup G)) where
  γ : ReturnGerm P
  θ : TimeGroup G
  continuous : D.IsContinuous
  good : γ.Good
  control (A : R.Bundle) : Control γ A

variable {D} {P : PrimePlaces R} {A : R.N}

namespace Sight
variable (s : Sight P D)

def probe : Leaf D A G → TimeGroup G → Probe (R.ofN A)
  | .fixed X, _ => .cut fun _ => X
  | .jet Y _, z => .cut fun n => turn D A (z * s.θ⁻¹ * tauBack n) Y
  | .step g, z => .mark (g z * scale z)

/-- A predicate on the depth window. -/
def atDepth (b : ℝ) (z : TimeGroup G) (e : Expr D A) :
    s.γ.Cut (R.ofN A) b :=
  e.eval fun x => (s.probe x z).window _ _

end Sight

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

abbrev delay (f : Profile G) (z : TimeGroup G) := f z * scale z

def Leaf.ext : Leaf D A Unit → Leaf D A G
  | .fixed X => .fixed X
  | .jet Y h => .jet Y h
  | .step g => .step (g.pull 1)

def ext (e : SeedExpr D A) : Expr D A := e.map Leaf.ext

namespace Sight
variable (s : Sight P D) (f : Profile G)

/-- Integrated colength. -/
def col (e : Expr D A) : ℝ := total s.γ f e s.probe

def gapAt (e d : Expr D A) (z : TimeGroup G) : ℝ :=
  gap (s.atDepth (delay f z) z e) (s.atDepth (delay f z) z d) / scale z

def g (e d : Expr D A) : ℝ := ∫ z, s.gapAt f e d z ∂kappa G

def d (e e' : Expr D A) : ℝ := s.g f e e' + s.g f e' e

end Sight
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
