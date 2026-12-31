module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Tower
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.SquareMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.PipeLaw

/-! Flight setting through two rig towers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I M : Type}
  {d : Bool}

open Wharf

/-- A wharf indexed by both faces. -/
structure Ceiling (K : Ac.{0}) [Tensor K] (I M : Type) (F G : Face) where
  S : Theme I
  yr : Years K S
  U : UFrame I
  m : S.Records
  r : Recipe U (yr.lamp m) M
  A : yr.Layouts
  B : yr.Layouts
  lx : Qty → Prop
  ly : Qty → Prop
  b : Atoll yr U m F G A B r lx ly

variable {F G : Face}

abbrev Ceiling.w (x : Ceiling K I M F G) : Wharf K I M :=
  ⟨x.S,x.yr,x.U,x.m,x.r,F,G,x.A,x.B,x.lx,x.ly,x.b⟩

abbrev ceiling (x : Wharf K I M) : Ceiling K I M x.F x.G :=
  ⟨x.S,x.yr,x.U,x.m,x.r,x.A,x.B,x.lx,x.ly,x.b⟩

variable {J : Type}
variable {x : Ceiling K I M F G} {y : Ceiling K J M F G}

structure Soar (x : Ceiling K I M F G) (y : Ceiling K J M F G) (d : Bool) where
  r : Tower x.w d
  r' : Tower y.w d
  π : x.U.Branch y.U
  P : Projector x.w.lot y.w.lot π
  α : house r.yrs x.U G x.m ⟶ house r'.yrs y.U G y.m
  leg : LensLeg ⟨P.scope⟩ (π := π) (x := r.yrs) (y := r'.yrs) (F := G) α

namespace Soar
variable (c : Soar x y d)

abbrev staticP :
    Projector (x.w.fixed.lot x.U F x.m) (y.w.fixed.lot y.U F y.m) c.π :=
  ⟨c.P.scope⟩

abbrev dynP :
    Projector (c.r.yrs.lot x.U G x.m) (c.r'.yrs.lot y.U G y.m) c.π :=
  ⟨c.P.scope⟩

theorem plug : c.P.Plugged :=
  ⟨c.leg.plug.whole,c.leg.plug.one⟩

abbrev left (_ : Soar x y d) (w : PIT.Grain (fun _ : I => K)) : x.w.Grain := x.w.lot.grain w
abbrev right (w : PIT.Grain (fun _ : I => K)) : y.w.Grain := y.w.lot.grain (rep c.π.base w)

theorem rises {w} (g : x.w.Grow (c.left w)) : y.w.Grow (c.right w) :=
  c.r'.e.valid.mp (c.leg.wing.right ⟨w,c.r.e.valid.mpr g⟩).2
