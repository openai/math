module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Rig

/-! The two traveler orientations in the twin workspace. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Haven
open _root_.CategoryTheory DG

variable {x : Haven K I Z} {y : Haven K J Z}
variable {X : x.h.X ⟶ y.h.X} {k : Perch.Core X}
variable {d : Unit → ℕ}



variable (x : Haven K I Z)

abbrev room (A : x.yr.Layouts) : Region x.L.M :=
  fun i => ((A i).regionSeed ⊔ (A i).regionTest)ᶜ

abbrev rigS (c : x.h.Valid x.U) : x.L.Rig false where
  gap := x.h.gap
  sale i := (x.h.B i).regionSeed
  room := x.room x.h.B
  gapOk := c.mono fun _ h => h.bank
  roomOk := c.mono fun _ h => h.y.region_room
  gap_le := c.mono fun _ h => h.gap_le
  via_le := c.mono fun _ h => sup_le h.seed_le h.test_le
  gap_sep := c.mono fun _ h => (h.seed_gap.sup_left h.test_gap).symm
  sep := Eventually.of_forall fun _ => (disjoint_compl_left.mono_right le_sup_left)

abbrev rigT (c : x.h.Valid x.U) : x.R.Rig true where
  gap := x.h.gap
  sale i := (x.h.C i).regionSeed
  room := x.room x.h.C
  gapOk := c.mono fun _ h => h.bank
  roomOk := c.mono fun _ h => h.z.region_room
  gap_le := Eventually.of_forall fun _ => le_sup_right
  via_le := Eventually.of_forall fun _ => le_sup_left
  gap_sep := c.mono fun _ h => h.seed_gap.symm
  sep := Eventually.of_forall fun _ => disjoint_compl_left.mono_right le_sup_left

