module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation

/-! # The ordinary seed at a starlight -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


-- This doesn't require a star finder or a mint ready.
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
  {F : Face} {m : f.records I} {c : Seal.Mode}

theorem ordinary : Ordinary (f.bare U F m c).root :=
  ordinary_of_rankOne _ <| .of_forall fun _ => Bench.rank_unit _


variable {O : Objective (f.years I) U F m} {slots : O.Scope}

lemma root_width (i : slots.Eye) : (O.plate i.p).tag.width = i.w := by
  change 0 + 0 + i.w = i.w
  simp only [zero_add]

lemma root_fee (i : slots.Eye) : (O.plate i.p).tag.yaw = i.fee := by
  change 0 + 0 + i.fee = i.fee
  simp only [zero_add]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
