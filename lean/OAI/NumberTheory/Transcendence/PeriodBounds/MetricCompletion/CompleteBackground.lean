module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskRestriction

/-!
# Complete background for stabilization at the auxiliary-register stage

Borrowing archimedean ambient system from OAI.NumberTheory.Transcendence.PeriodRelations.Cell (MatrixIso/AdmissibleGate
definitional data compatibility via OperatorBounds.ArchDoor). This will allow
giving Archimedean spaces special disk structure. Use the default
stabilization at the other place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

namespace BackgroundEmbedding

variable (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i))

local notation "Z" => Stable (Cell (b.env s p))

@[implicit_reducible] def archWires : Wires (fun A : Safe b.arch => Z A.post) where
  run g := run g.toDoor
  pack := pack (X := Z)
  vac := vac (X := Z)
  run_id := run_id (X := Z)
  run_inv g := run_inv (X := Z) g.toDoor
  run_inv' g := run_inv' (X := Z) g.toDoor
  run_seq g h := run_seq (X := Z) g.toDoor h.toDoor
  run_par g h := run_par (X := Z) g.toDoor h.toDoor
  run_swap := run_swap (X := Z)
  run_assoc := run_assoc (X := Z)
  run_left := run_left (X := Z)
  run_right := run_right (X := Z)

attribute [local instance] archWires

def arch : Gallery (Hall (.arch b s p)) where
  Y A := Z A.post
  wires := archWires b s p
  market := {
    vol_run g := LatticeAction.vol_run (X := Z) g.toDoor
    run_sup g := LatticeAction.run_sup (X := Z) g.toDoor
    run_inf g := LatticeAction.run_inf (X := Z) g.toDoor
    run_shift g := LatticeAction.run_shift (X := Z) g.toDoor
    vol_pack := LatticeAction.vol_pack (X := Z)
    sup_pack := LatticeAction.sup_pack (X := Z)
    inf_pack := LatticeAction.inf_pack (X := Z)
    shift_pack := LatticeAction.shift_pack (X := Z)
  }
  saturated := {
    split {A B} := Saturated.split (X := Z) (A := A.post) (B := B.post)
  }
  send x := Stable.pure x.toCell
  dist_send x y := Stable.dist_pure x.toCell y.toCell
  send_vac := Stable.pure_vac (X := Cell _)
  send_run g x := by
    rw [Zone.toCell_run]
    exact Stable.pure_run ..
  send_pack x y := by
    rw [Zone.toCell_pack]
    exact Stable.pure_pack ..
  vol_send x := Stable.vol_pure x.toCell
  send_shift x t := Stable.pure_shift x.toCell t
  send_sup x y := Stable.pure_sup x.toCell y.toCell
  send_inf x y := Stable.pure_inf x.toCell y.toCell

end BackgroundEmbedding

def gallery (C : PriceSystem ι) : Gallery (Hall C) := by
  induction C using PriceSystem.split with
  | arch b s p => exact BackgroundEmbedding.arch b s p
  | frost => exact .standard _

end OAI.NumberTheory.Transcendence.PeriodBounds
