module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.Endpoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1.ReadRaster
public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Boarding
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Using E1 at boarding operands

A comparison together with price credential extends the
canonical station. Likewise one can use any other station
on that screen/price, via ReadScreen.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open _root_.CategoryTheory DG
open scoped Ac

set_option autoImplicit false

-- reduce defeq costs
set_option backward.isDefEq.lazyProjDelta false

open Pair Probe

namespace Endpoint

variable {ι : Type} {L : Lab ι} {V : L.Venue} {H : Heart} (e : Endpoint V H)
variable {s : Lab.Stencil Unit ι} {k pad : ℕ} (q : e.test.Pencil (one k) s)

abbrev raster (p : Plate k pad) : Raster p.panel e.room.C.triCat e.K where
  view i := e.Γ (q.f.obj (ln k (p.grade i)))
  edge t n j i := e.beam (q.f.map (p.cross t n j i))

abbrev screen (p : Plate k pad) := (e.raster q p).screen p.budget

/-- Destination credential. -/
structure Priced (p : Plate k pad) (z : ι → ℂ) : Prop where
  mem : z ∈ L.tube
  projects : (e.screen q p).Projects (e.room.P.price z)

theorem display ⦃z⦄ (h : z ∈ L.tube) :
    (V.P.price z).Display (e.room.P.price z) e.j.untri :=
  DMap.shows_one.mp (e.shows h)

end Endpoint

open Illum Exchange.Borealis Tramline Supply

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {spool : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode} {wide : PIT.Qty → Prop}

abbrev Over (x : Bare spool F m c wide) := Endpoint x.O.venue x.O.fol.studio.heart

variable {x : Bare spool F m c wide} {k : ℕ}

abbrev Reading (x : Bare spool F m c wide) (e : Over x) (t : Beamlet x.O k)
    (q : e.test.Pencil (one k) t.s) :=
  Compare x.O.fol.studio (m := c) e t.pencil q

namespace Compare
variable {e : Over x} (g : Boarding x k) {q : e.test.Pencil (one k) g.t.s}

abbrev raster (r : Reading x e g.t q) :
    ReadRaster e.j e.loc g.band.raster (e.raster q g.p) where
  read i := r.read (ln k (g.p.grade i))
  edge X t n j i := r.beam (g.p.cross t n j i) X

abbrev screen (r : Reading x e g.t q) :=
  (r.raster g).screen g.p.budget

abbrev spyglass (r : Reading x e g.t q) : Spyglass g.station e.j :=
  (r.screen g).spyglass g.station (e.room.P.price g.fee)

theorem good (r : Reading x e g.t q) (p : e.Priced q g.p g.fee) :
    (r.spyglass g).Good :=
  (r.screen g).good g.station (e.display p.mem) e.scale p.projects

end Compare

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
