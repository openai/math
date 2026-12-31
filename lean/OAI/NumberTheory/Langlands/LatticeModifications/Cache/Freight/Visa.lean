module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion

/-! Two levels of tour license. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {F : Face}

/-- Strict or open license. -/
abbrev visa (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (tight : Bool) : Antennas.Permit (x.machine m) :=
  fun v w e => (x.garden U F m).Legal e ∧ (tight → v.ag = w.ag)

theorem visa_ok (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (tight : Bool) : Honest x U F m (visa x U F m tight) :=
  fun _ _ _ => And.left

variable {d : Unit → ℕ} {s : Lab.Stencil Unit F} {H : Heart}
variable (e : Expansion x U) (a : Pole e.plus U F m d s H)

abbrev tuned (tight : Bool) :=
  (e.base a).flute (visa e.plus U F m tight)

theorem tuned_boards (tight : Bool) : (tuned e a tight).Boards e.room :=
  fun _ _ _ h g => ⟨garden_legal h g, fun _ => h⟩
