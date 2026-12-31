module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch.ClearTack
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # Bare kite kit -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT Emission Supply DG _root_.CategoryTheory

namespace PIT

variable {I D ι : Type} {M : Machine I}

theorem Kite.OpenSky.mono {s : Station I} {p : Lamps M} {l m : Region M}
    {a b : Stamp M} {w : Kite M a b} (h : w.OpenSky s p l)
    (e : ∀ᶠ i in s.U.f, l i ≤ m i) :
    w.OpenSky s p m :=
  ⟨h.support.map (fun _ k => (k.and e).mono fun _ x y z =>
    (x.1 y z).mono x.2), h.blows⟩


variable [AddCommGroup D] [Serre.Available.{0}]

/-- Outputs for equal-scale comparison at bare stations.

* `fly` furnishes a basic kite with exterior support and `OpenSky` properties,
  at any pair of stamps of same limiting scale, with any given bank zone.
* `loft` allows any choice of such kite (now requiring support away from
  seed and tester regions, i.e. inside `B.outer`). It gives isomorphisms and
  explicit calculations via `PIT.Punch.ClearTack`.
-/
structure Playbill.Upwind (B : Playbill M D ι) (v : Viewer M) : Prop where
  setup : B.Setup
  bank : BankZone B.edict.st.U B.outer
  fly {a b : Stamp M} {r} (ha : a.Scaled B.edict.st r) (hb : b.Scaled B.edict.st r)
    {l : Region M} (zone : BankZone B.edict.st.U l) :
    ∃ w : Kite M a b, w.OpenSky B.edict.st v.lamp l
  loft {G : Graph} {T : Type} [SmallCategory T] {X : Punch B G T}
    {a b r t} {w : Kite M a b}
    (runs : X.ruler.Runs B.edict)
    (p : X.placed a r) (q : X.placed b t)
    (sky : w.OpenSky B.edict.st v.lamp B.outer) :
    X.Loft v w

theorem Playbill.Upwind.permanent
    {B : Playbill M D ι} {v : Viewer M} (u : B.Upwind v)
    {G : Graph} {T : Type} [SmallCategory T] {X : Punch B G T}
    (runs : X.ruler.Runs B.edict) :
    X.placed B.stamp 1 :=
  Abacus.placed_reset (a := X.abacus B.stamp) u.setup runs.accepts _

end PIT


class UpwindLaw : Prop where
  winds [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K]
    {S : Theme I} {U : UFrame I} {x : Years K S} {p s F m}
    (h : x.Grown U p s F m) :
    ((x.stage U).bill F m).Upwind (x.viewer m)

end OAI.NumberTheory.Langlands.LatticeModifications
