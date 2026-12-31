module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Coast.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Rig

/-! Stamp-pair at the wharf markers: issued dry -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf

variable {x : Wharf K I Z} {d : Bool}
open Rig

structure At (x : Wharf K I Z) (s t : Stamp x.M) : Prop where
  mark : s.mark = (initL x).mark
  mark' : t.mark = (initR x).mark
  left : s.Scaled (x.m.station x.U x.F) 1
  right : t.Scaled (x.m.station x.U x.G) 1

variable {s t : Stamp x.M}

theorem at_init : x.At (initL x) (initR x) := ⟨rfl,rfl,x.b.stamped.left,x.b.stamped.right⟩

theorem At.stamped (h : x.At s t) : x.b.Stamped s t :=
  ⟨h.left,h.right,by rw [h.mark,h.mark']; exact x.b.sync⟩

namespace Buoy
variable {v : x.To H} (z : x.Buoy l v)

theorem nest (d) {a w : x.Grain} {p}
    (h : x.At z.score.stamp z.score.stamp') (r : x.b.Regular z.a)
    (o : x.On a p) (g : x.Grow w) : z.Nest d a p w :=
  have f := (o.order z.a g).nest d r
  have k : ∀ᶠ i in x.U.f, x.m.kit i ≤ x.m.kit i := Eventually.of_forall fun _ => le_rfl
  ⟨f.static,g,f.moving,h.stamped,
    ⟨o.seed,f.here.white,x.b.left.fits_seed k h.mark o.seed,
      x.b.left.fits_packet k h.mark p⟩,
    f.there.mono fun _ q => ⟨g,q.white,x.b.right.fits_seed k h.mark' g,
      x.b.right.fits_packet k h.mark' _⟩⟩

end Buoy


structure Rising (r : x.Rig d) (s t : Stamp x.M) where
  L : Road (initL x).batch s.batch
  left : Scrip (x.m.station x.U x.F) x.Lamp r.gap (initL x) s L
  kite : Kite x.M (initR x) t
  sky : kite.OpenSky (x.m.station x.U x.G) x.Lamp r.room
  wind : x.b.Offers ∨
    Dry (x.m.station x.U x.F) x.Lamp (initL x) s L ∧
    Dry (x.m.station x.U x.G) x.Lamp (initR x) t (kiteRoad kite)

abbrev Rising.pair {r : x.Rig d} (g : Rising r s t) : r.Pair s t :=
  ⟨_, _, g.left, .kite _ g.sky, g.wind⟩

theorem rise [GeneralizedBooleanAlgebra Z] [TowKit]
    (b : x.Sound) (r : x.Rig d) (h : x.At s t) :
    Nonempty (Rising r s t) :=
  let ⟨_,sk,dry⟩ := dry_kite b.left at_init.left h.left h.mark.symm r.gapOk
  let ⟨_,sk',dry'⟩ := dry_kite b.right at_init.right h.right h.mark'.symm r.roomOk
  ⟨_,.kite _ sk,_,sk',.inr ⟨dry,dry'⟩⟩

