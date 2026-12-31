module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Reverb
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship.Convey

/-! Movement of both axes through the joint band. -/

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

open Projector ArithmeticShtukas.Galley

variable [GeneralizedBooleanAlgebra M] [LowSaleAPI] (g : Fair j l)
variable {s t v u : CoreGrain K I} {p p' : x.w.Parcel} {q q' : y.w.Parcel}

theorem rings_wire (dir : d = false)
    (f : w.Slip p q) (h : Pitch c s p q v) (k : Pitch c t p q v)
    (F : Shoot x.w.M (c.left s) (c.left t))
    (P : Shoot y.w.M (c.right s) (c.right s))
    (G : Shoot y.w.M (c.right s) (c.right t))
    (sold : Sold c.P s t F P G)
    (Fok : x.w.Spins (bend (x := x.w) F p))
    (Pok : y.w.Spins (bend (x := y.w) P q))
    (Gok : y.w.Spins (bend (x := y.w) G q)) :
    (ring w g f h).Move (ring w g f k)
      (lead (x := x.w) F p (c.left v))
      (lead (x := y.w) P q (c.right v))
      (lead (x := y.w) G q (c.right v)) := by
  subst d
  exact Airship.move_belt (g.toReady.playable w) (held w g f h) (held w g f k)
    (Buoy.roll w.westSet.lee Fok)
    (Buoy.roll w.eastSet.lee Pok)
    (Buoy.roll w.eastSet.lee Gok)
    (((sold.tolls w.band).wl w.z.stamp).wr f)

theorem rings_arch (dir : d = false)
    (f : w.Slip p q) (f' : w.Slip p' q')
    (h : Pitch c s p q v) (k : Pitch c s p' q' v)
    (F : x.w.Tester p p') (G : y.w.Tester q q')
    (z : Strip.Trades f f' F.mx G.mx)
    (Fok : x.w.Spins (arch (x := x.w) (c.left s) F))
    (Gok : y.w.Spins (arch (x := y.w) (c.right s) G)) :
    Carry (ring w g f h).iso (ring w g f' k).iso
      ((flute j l).tube.stroke (Wharf.span (x := x.w) (c.left s) F (c.left v)))
      ((flute' j l).tube.stroke (Wharf.span (x := y.w) (c.right s) G (c.right v))) := by
  subst d
  exact Airship.carry_belt (g.toReady.playable w) (held w g f h) (held w g f' k)
    (Buoy.roll w.westSet.lee Fok) (Buoy.roll w.eastSet.lee Gok)
    (z.wl (w.z.stamp.mul (w.band.seed s)))

theorem rings_run (dir : d = true)
    (f : w.Slip p q) (h : Pitch c s p q v) (k : Pitch c s p q u)
    (F : Shoot x.w.M (c.left v) (c.left u))
    (P : Shoot y.w.M (c.right v) (c.right v))
    (G : Shoot y.w.M (c.right v) (c.right u))
    (sold : Sold c.P v u F P G)
    (Fok : x.w.Runs F) (Pok : y.w.Runs P) (Gok : y.w.Runs G) :
    (ring w g f h).Move (ring w g f k)
      (haul (x.b.box (c.left s) p) F)
      (haul (y.b.box (c.right s) q) P)

      (haul (y.b.box (c.right s) q) G) := by
  subst d
  exact Airship.move_haul (g.toReady.playable w) (held w g f h) (held w g f k)
    (Buoy.move w.westSet.lee Fok) (Buoy.move w.eastSet.lee Pok)
    (Buoy.move w.eastSet.lee Gok)
    (sold.tolls w.band)
