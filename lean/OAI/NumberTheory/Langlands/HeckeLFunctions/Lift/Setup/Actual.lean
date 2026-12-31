module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DSym
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TSym
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Still
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.DecMor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Phi.SquareLift

/-!
# Lift extension by generators

Paper 3 §10. `Packet` specifies a generator from a sequence of rows. Each
row requires an ordinary lift on the power-bounded subring, and a trace
(a principal term with divisor test) on a fixed deletion. The notation
`Still` ensures all points used give form symbols.

The extension uses the largest subpresheaf contained in the span of
generators; as shown separately, this is the span itself under our
assumptions (`Good` setup and availability of Ω).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k] {D : Display k} {P : Type}
variable (U : Setup D P)

/-- Coefficient presheaf T. -/
abbrev ts : VP D := decPull (Deco.tSheaf k) U.family

/-- Coefficient presheaf D. -/
abbrev ds : VP D := decPull (Deco.dSheaf k) U.family

/-- Ordinary square. -/
abbrev SquarePt (X) := Square ℚ (U.dec X).Still

/-- Tensor entry. -/
def tensor (X) (x : ℕ → U.SquarePt X) : VAt U.ts X :=
  (U.dec X).tsq (fun i => (U.dec X).stillQ (x i))

variable [AddCommGroup P] [Module ℝ P]

/-- One row. -/
def Row (X : D.Test) (s : U.ord.S) (p e : P) (x : U.SquarePt X)
    (y : Trop k (U.dec X).Mer) : Prop :=
  ∃ h : U.Access s X, ∃ a b,
    Phi.LiftOf (U.dec X).Still.subtype x a ∧
    U.ord.Trace s X p e b ∧
    y = Trop.map ((U.dec X).inc ≫ (U.dec X).mer).hom a - Trop.map (U.eval h).hom b

variable [Lattice P]

/-- Generator data. -/
structure Packet (X : D.Test) (s : U.ord.S) (p : P) (x : ℕ → U.SquarePt X)
    (y : (U.dec X).DSeq) : Prop where
  fit : U.ord.Fits s p
  ok : (U.dec X).DOk y
  rows : ∃ r : P, 0 ≤ r ∧ U.ord.Fits s r ∧ ∃ ε : ℕ → ℝ, (∀ i, 0 < ε i) ∧
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ i, U.Row X s p (ε i • r) (x i) (y i)

/-- Generator. -/
def Gen (X) (t : VAt U.ts X) (p : P) (d : VAt U.ds X) : Prop :=
  ∃ s x y, U.Packet X s p x y ∧ U.tensor X x = t ∧ (U.dec X).dsym y = d

/-- Presentations. -/
def span (X) : Submodule ℝ ((VAt U.ts X × P) × VAt U.ds X) :=
  Submodule.span ℝ {z | U.Gen X z.1.1 z.1.2 z.2}

/-- Lift extension. -/
abbrev ext : Extension D P where
  T := U.ts
  D := U.ds
  present := VSub.interior U.span

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
