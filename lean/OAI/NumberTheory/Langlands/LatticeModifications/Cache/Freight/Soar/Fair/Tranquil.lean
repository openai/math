module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Reverb

/-! Calm in either tower. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory
open Wharf

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J M : Type} {F G : Face} {d : Bool}
variable {x : Ceiling K I M F G} {y : Ceiling K J M F G}

namespace Soar

variable {c : Soar x y d}
variable {σ : Type} [Fintype σ] {D : σ → ℕ} {a : Lab.Stencil σ F}
variable {E : Unit → ℕ} {b : Lab.Stencil Unit G}
variable {j : LensDial c.staticP D a} {l : LensDial c.dynP E b}
variable (w : Drum j l)

variable [GeneralizedBooleanAlgebra M]

theorem Fair.calm (g : Fair j l) : Calm (x := x.w) (flute j l) c.r.gap :=
  g.xOk.calm c.r.toRig g.reg (tuned_boards c.r.e (c.leg.pole l) true)

theorem Fair.calm' (g : Fair j l) : Calm (x := y.w) (flute' j l) c.r'.gap :=
  g.yOk.calm c.r'.toRig g.reg' (tuned_boards c.r'.e (c.leg.echo l) true)
