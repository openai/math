module

public import OAI.Combinatorics.Langlands.LatExpr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-!
# Local expressions in the jet law

Paper 2, common language for `fc:Q:scalar-law` and `fc:axes:jets`. We use
primal cuts. The depth window runs from `-b δ_p` to zero; at a point z and
profile f, `b = f z * exp(time z)`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections TimeGroup _root_.MeasureTheory

variable {R : Arith} {A : R.Bundle} {P : PrimePlaces R}

/-- Inputs to lattice operations on a coefficient window. -/
inductive Probe (A : R.Bundle)
  /-- A cut varying with horizon center `n`. -/
  | cut (X : ℝ → A.Cut)
  /-- Vanishing on a suffix of the window, specified by depth (clipped). -/
  | mark (depth : ℝ)

/-- Interpretation at a germ, in the window of depth b. -/
def Probe.window (γ : ReturnGerm P) (b : ℝ) : Probe A → γ.Cut A b
  | .cut X => γ.bar A b X
  | .mark c => γ.cutOf fun i => (P.projDepth i.2.1 b (min b (max c 0)) A.obj).ker

/-- Local codimension / colength, in germ units. -/
def colen {ι : Type*} (γ : ReturnGerm P) (b : ℝ) (e : LatExpr ι) (X : ι → Probe A) : ℝ :=
  gap ⊤ (e.eval fun i => (X i).window γ b)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Normalized colength function of z, in the window of depth f(z) · scale(z). -/
def density {ι : Type*} (γ : ReturnGerm P) (f : Profile G) (e : LatExpr ι)
    (X : ι → TimeGroup G → Probe A) (z : TimeGroup G) : ℝ :=
  colen γ (f z * scale z) e (fun i => X i z) / scale z

/-- Integrated colength. -/
def total {ι : Type*} (γ : ReturnGerm P) (f : Profile G) (e : LatExpr ι)
    (X : ι → TimeGroup G → Probe A) : ℝ :=
  ∫ z, density γ f e X z ∂kappa G

/-- The leaves in the jet law. -/
inductive Input (A : R.Bundle) (G : Type) [TopologicalSpace G] [MeasurableSpace G]
  /-- A fixed coefficient cut. -/
  | fixed (X : A.Cut)
  /-- An active (horizontal) coefficient cut. -/
  | jet (Y : A.Cut)
  /-- A vanishing profile. -/
  | step (g : Profile G)

/-- Local interpretation of an input, given action and germ return θ. -/
def Input.probe (act : TimeGroup G → A.Cut → A.Cut) (θ : TimeGroup G)
    (x : Input A G) (z : TimeGroup G) : Probe A :=
  match x with
  | .fixed X => .cut fun _ => X
  | .jet Y => .cut fun n => act (z * θ⁻¹ * tauBack n) Y
  | .step g => .mark (g z * scale z)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
