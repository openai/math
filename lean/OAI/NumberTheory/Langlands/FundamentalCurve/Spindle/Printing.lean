module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cabinet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Print
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace

/-!
# Through stopping
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Var Mirror
open scoped Ac

variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {M : ModeAlg}
variable (D : R.wires.SubRightAct (TimeGroup G)) (q : TimeGroup G → M.Mat)
variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
variable [∀ {I : Type} (U : UFrame I), Space (Raw U R)]
variable {I : Type} {U : UFrame I} [U.CI] (S : Stage M N (Raw U R))

/-- Output of the Spindle construction in a frame.
For every unit-size cloud with finite external label type,
produces a compatible Studio, Diorama, Print and Cabinet simultaneously.
Ensure the `Space` choices on all raw categories are specified.
-/
structure Printing : Prop where
  bloom : Bloom S
  make {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    (τ : BaseToll Λ) {J : Type} (V : UFrame J) [V.CI]
    {x : J → Raw U R} (r : Negative S x Λ) (cloud : IsCloud V r τ) :
    ∃ (I' : Type) (U' : UFrame I') (_ : U'.CI) (X : Clear U' R)
      (p : Print V r (amber U' R X))
      (d : Diorama M Λ x (amber U' R X))
      (k : Cabinet D M X),
      p.hub.Linear ∧ p.Ready τ d.Free d.s.Bid ∧ d.Valid V τ ∧ k.Valid d.s q ∧
      p.cell = d.l.cell ∧ p.land = d.land

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
