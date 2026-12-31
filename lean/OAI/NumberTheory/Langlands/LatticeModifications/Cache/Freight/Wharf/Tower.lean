module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Visa

/-! Expanded rig. Dynamic chamber can use sale region of the rig; exterior kick. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I M : Type}
  {x : Wharf K I M} {d : Bool}

namespace Wharf

abbrev annual (x : Wharf K I M) := x.yr.resize x.B
abbrev fixed (x : Wharf K I M) := x.yr.resize x.A

structure Tower (x : Wharf K I M) (d : Bool) extends Rig x d where
  rises : ∀ᶠ i in x.U.f, x.gardenZ i ≤ sale i
  airspace : room = fun i => (sale i ⊔ (x.B i).regionTest)ᶜ

namespace Tower

variable (r : x.Tower d)

abbrev e : Expansion x.annual x.U := ⟨r.sale,r.rises⟩
abbrev yrs := r.e.plus

theorem outer : (bill r.yrs x.U x.G x.m).outer = r.room :=
  r.airspace.symm
