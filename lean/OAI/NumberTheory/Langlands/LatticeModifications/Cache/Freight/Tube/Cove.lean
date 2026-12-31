module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Froth
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.StackRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Seaway

/-! Two-slot motions in a cove. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

open Tide

namespace Tube
variable (a : Tube l H M) (d : Bool) (z : Recipe a.U a.lamps Z)

structure Cove (z : Recipe a.U a.lamps Z) where
  s : PIT.Station I
  left : PIT.Station I
  right : PIT.Station I
  fork : left.Fork right (a.st s)
  A : Finset ℕ
  B : Finset ℕ
  lM : Muzzle left ((a.st s).onSlots A)
  rM : Muzzle right ((a.st s).onSlots B)
  lpad : 0 ≤ left.pad
  rpad : 0 ≤ right.pad
  basin : Basin (a.st s) a.lamps A B
  wide : Qty → Prop
  exact_ : a.via.Exact

variable {a z} (c : Cove a z)

namespace Cove

def Offers := Bridges (a.st c.s) a.lamps c.A c.B z c.wide

def Sync (m n : I → Marker) := ∃ o, c.fork.Sync m n o

abbrev canal := a.canal d c.s c.basin

structure Wallet (x : Qty) (y cost : T → Qty) (m n : I → Marker)
    (p : Batch M.N) (q : Parcel T M) : Prop where
  sync : c.Sync m n
  here : Froth c.left x m p
  there : ∀ᶠ t in l, Froth c.right (y t) n (q t)
  sum : ∀ᶠ t in l, cost t = x + y t ∧ c.wide (cost t)

namespace Wallet
variable {c} {x : Qty} {y cost : T → Qty} {m n m' n' : I → Marker}
variable {p p' : Batch M.N} {q q' : Parcel T M}
variable (w : c.Wallet x y cost m n p q)
include w

theorem ocean :
    ∀ᶠ t in l, Ocean (a.st c.s) (x + y t) (Freight.joint d p (q t)) := by
  obtain ⟨o,s⟩ := w.sync
  filter_upwards [w.there] with t h
  obtain ⟨_,_,f⟩ := (w.here.join s d h).swell
  exact ⟨_,_,_,f⟩

theorem earn {i : a.obj (fun t => Freight.joint d p (q t)) ≅
      a.obj (fun t => Freight.joint d p' (q' t))}
    (w' : c.Wallet x y cost m' n' p' q')
    (offers : c.Offers)
    (path : (c.canal d x y).manifest.Path i) :
    Earn (a.collateral z cost _) (a.collateral z cost _) i := by
  apply maritime path offers c.exact_
  filter_upwards [w.sum,w.ocean d,w'.ocean d] with t ⟨e,h⟩ u v
  exact ⟨e,e ▸ h,u,v⟩

theorem anchor : (c.canal d x y).anchor.node p :=
  w.here.boats c.lpad c.lM

theorem moving : ∀ᶠ t in l, ((c.canal d x y).moving t).node (q t) :=
  w.there.mono fun _ h => h.boats c.rpad c.rM

end Wallet

variable {p q s u u' : Batch M.N}

/-- State an overridable motion. -/
structure Charter (k : Road a.stamp s) (r : Road u u')
    (p q : Batch M.N) (v : Grain M.N)
    (R : Region M) (cost : T → Qty) where
  x : Qty
  y : T → Qty
  seed : a.seed v
  static : Skims c.left a.lamps x r p q
  moving {b} : a.seed b → b.ag = v.ag →
    ∀ᶠ t in l, Skims c.right a.lamps (y t) k b.box (a.tick t)
  permit : a.Permit R
  su : roadUses a.U R r
  zone : Region M
  ku : roadUses a.U zone k
  apart : Apart a.U zone R
  start : ∃ m n, c.Wallet x y cost m n (stack u p q) (a.fare v)
  stop : ∃ m n, c.Wallet x y cost m n (stack u' p q) ((a.dial s).fare v)

namespace Charter
variable {c} {k : Road a.stamp s} {r : Road u u'}
variable {cost : T → Qty} {R : Region M} {v : Grain M.N}
variable (h : c.Charter k r p q v R cost)

def notice : Notice d k (stackRoad r p q) v R where
  c := c.canal d h.x h.y
  seed := h.seed
  permit := h.permit
  su := stackRoad_uses h.su _ _
  zone := h.zone
  ku := h.ku
  apart := h.apart
  path := (r.all_map ..).mpr (h.static.mono fun _ w => w.edge c.basin c.lM)
  runs {b} seed ag :=
    ((Tour.all_eventually l k
      (fun t {_ _} f => Buoyant c.right a.lamps (h.y t) ((f.wr b.box).wr (a.tick t)))).mpr
      (h.moving seed ag)).mono fun _ w =>
        w.mono fun _ e => e.edge c.basin.symm c.rM

theorem earns (offers : c.Offers) : (h.notice d).raise.Earns z cost :=
  let ⟨_,_,w⟩ := h.start
  let ⟨_,_,w'⟩ := h.stop
  w.earn d w' offers (h.notice d).raise.path

