module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Grand

/-!
# Diorama

Columns of charts for the Reactor, aligned with a Studio via
a Ledger.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle Var MeasureTheory Mirror Hull
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Tensor C]
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [Tensor D]
variable {I : Type}

structure Diorama (M : ModeAlg) (Λ : Type) [MeasurableSpace Λ] (x : I → C) (Z : D) where
  s : Studio M Z
  l : Ledger Λ Z
  grand (w : Tree) : Grand (fun i => w.eval (x i)) (w.eval Z)

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {x : I → C} {Z : D}

/-- Price zero on rowwise transverse probes. -/
def Studio.Bid (s : Studio M Z) (w : Tree) (c : Col)
    (z : w.channel → ℤ) (K : Studio.cut Z w c) : Prop :=
  s.reg w c K ∧
  ∀ (p : Phase M w) (u : w.channel → ℝ),
    (∀ i, (∑ j, z (i,j) * u (i,j)) = 0) →
    (s.d w c p).deg K (probe 0 u) = 0

namespace Diorama

variable (d : Diorama M Λ x Z)

def Free (w : Tree) (i : I) (c : Col) (K : Sb (c.eval (w.eval (x i)))) : Prop :=
  let f := (d.grand w).pre i c
  f.reg K ∧ f.deg K = 0

abbrev land (w : Tree) := (d.grand w).land

structure Valid [Space C] [Space D] (U : UFrame I) (τ : BaseToll Λ) : Prop where
  studio : d.s.Valid
  ledger : d.l.Valid d.s
  cal : d.l.Calibrated M.a τ
  shows (w) : (d.grand w).Shows U M.a⁻¹ (d.l.cost M.a⁻¹ w)
  lands (w) : (d.grand w).Lands (fun _ => Space.scalar _) (Space.scalar _)
  salary (w c) : d.l.Salaried d.s w c ((d.grand w).post c)

end Diorama

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
