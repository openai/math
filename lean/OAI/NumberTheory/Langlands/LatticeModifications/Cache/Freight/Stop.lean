module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Identity shots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

theorem toll_id (p) (w) : toll (Tape.id M p) w = .id M _ := by
  unfold toll Shoot.fromWire
  funext i
  beta_reduce
  rw [Tape.fire_id, (M.bench i).A.wl_aid]
  rfl

theorem haul_id (p) (w) : haul p (Shoot.id M w) = .id M _ := by
  funext i
  unfold haul Shoot.id Shoot.val Ent.id Ent.ofEq
  rw [Car.whiskR_regrade, Car.whiskR_pure, (M.bench i).A.wr_aid]

  rfl
