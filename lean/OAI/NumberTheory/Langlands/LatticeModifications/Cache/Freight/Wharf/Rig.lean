module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Nudge

/-! Three banks at a wharf. Kick the static stamp inside the gap; kick the dynamic stamp in a room apart from the whole sale-region. Both kicks leave the X-axis motion alone. -/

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

abbrev route (x : Wharf K I Z) (d : Bool) := if d then x.gardenZ else x.fieldZ

structure Rig (x : Wharf K I Z) (d : Bool) where
  gap : Region x.M
  sale : Region x.M
  room : Region x.M
  gapOk : BankZone x.U gap
  roomOk : BankZone x.U room
  gap_le : ∀ᶠ i in x.U.f, gap i ≤ sale i
  via_le : ∀ᶠ i in x.U.f, x.route d i ≤ sale i
  gap_sep : Apart x.U gap (x.route d)
  sep : Apart x.U room sale

structure Sound [GeneralizedBooleanAlgebra Z] (x : Wharf K I Z) : Prop where
  count : x.b.Counts
  left : Aboard (x.m.station x.U x.F) x.Lamp
  right : Aboard (x.m.station x.U x.G) x.Lamp

variable (r : x.Rig d)

theorem Rig.bank : BankZone x.U r.sale := by
  filter_upwards [r.gapOk,r.gap_le] with i h l
  exact h.mono l

theorem Sound.calm [GeneralizedBooleanAlgebra Z] (h : x.Sound)
    {u : x.Fife l H} (reg : x.b.Regular u) (board : u.Boards r.sale) : Calm u r.gap :=
  ⟨reg,h.count,h.left,h.right,board.mono r.gap_le,r.gapOk⟩


namespace Rig
abbrev initL (x : Wharf K I Z) := permanent x.yr x.U x.F x.m
abbrev initR (x : Wharf K I Z) := permanent x.yr x.U x.G x.m

structure Pair (s t : Stamp x.M) where
  L : Road (initL x).batch s.batch
  R : Road (initR x).batch t.batch
  left : Scrip (x.m.station x.U x.F) x.Lamp r.gap (initL x) s L
  right : Scrip (x.m.station x.U x.G) x.Lamp r.room (initR x) t R
  wind : x.b.Offers ∨
    Dry (x.m.station x.U x.F) x.Lamp (initL x) s L ∧
    Dry (x.m.station x.U x.G) x.Lamp (initR x) t R

abbrev stop : r.Pair (initL x) (initR x) := ⟨_,_,.rest,.rest,.inr ⟨dry_rest,dry_rest⟩⟩

/-- Stamp pair fits a score. -/
structure Set (s : x.Score l) (v : x.To H) where
  pair : r.Pair s.stamp s.stamp'
  board : (s.flute v).Boards r.sale
  ok : v.Exact

namespace Set
variable {r} {s : x.Score l} {v : x.To H}
variable (c : r.Set s v)

abbrev fathom : Fathom (s.flute v) x.F s.stamp s.stamp' :=
  ⟨_,_,_,_,_,c.pair.left,c.pair.right,r.gap_le,r.sep,c.board,c.ok⟩

abbrev buoy : x.Buoy l v := ⟨s,c.fathom,c.pair.wind.imp_right fun h => ⟨h.1,h.2⟩⟩


theorem lee : c.buoy.c.Leeward (x.route d) := by
  have m : Apart x.U r.room (x.route d) := by
    filter_upwards [r.sep,r.via_le] with i h e
    exact h.mono_right e
  exact ⟨r.gap_sep,m⟩

