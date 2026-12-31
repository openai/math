module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.FlagMotion

/-! A pair of stamp kicks woven into the earnings criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}

namespace Atoll
variable {r : Recipe U (x.lamp m) Z} {lx ly}
variable {a : Flute (x.resize B) U G m l H}
variable {b : Atoll x U m F G A B r lx ly}
variable {s t : Stamp (x.machine m)}
variable {v w : Grain (x.machine m).N} {p : Packet (x.resize A) U F m}
variable {q : T → Qty}



open Tube

structure Fathom (a : Flute (x.resize B) U G m l H) (F : Face)
    (s t : Stamp (x.machine m)) where
  R : Region (x.machine m)
  P : Region (x.machine m)
  zone : Region (x.machine m)
  static : Road (permanent x U F m).batch s.batch
  moving : Road a.tube.stamp t.batch
  valid : Scrip (m.station U F) (x.lamp m) P (permanent x U F m) s static
  live : Scrip (m.station U G) (x.lamp m) zone (permanent x U G m) t moving
  le : ∀ᶠ i in U.f, P i ≤ R i
  apart : Apart U zone R
  permit : a.Boards R
  exact_ : a.via.Exact

variable (c : Fathom a F s t) (h : b.Nest a s t v w p q)

def charter :
    (b.cove c.exact_).Charter c.moving c.static v.box p.val.box w c.R q where
  x := cost (x := x.resize A) v p
  y := a.cost w
  seed := h.seed
  static := b.left.skims c.valid h.stamps.left h.here
  moving {g} seed ag := h.there.mono fun i k => by
    have e := b.right.skims c.live h.stamps.right (k.ag seed ag)
    have eq : g.width = w.width := congr_arg Aglet.width ag
    rw [eq] at e
    exact e
  permit := c.permit.permit
  su := c.valid.uses.mono fun _ e => e.mono c.le
  zone := c.zone
  ku := c.live.uses
  apart := c.apart
  start := ⟨_,_,h.reset.wallet _⟩
  stop := ⟨_,_,h.wallet _⟩

abbrev Nest.notice (d : Bool) :=
  (charter c h).notice d

theorem Nest.earns (d : Bool) (o : b.Offers) : (h.notice c d).raise.Earns r q :=
  (charter c h).earns d o

variable {G' : Region (x.machine m)}
    {v' w' : Grain (x.machine m).N} {p' : Packet (x.resize A) U F m} {q' : T → Qty}
    {d : Bool}

def Fathom.Leeward (G' : Region (x.machine m)) :=
  Apart U c.P G' ∧ Apart U c.zone G'

abbrev Nest.flag (d : Bool) := (h.notice c d).raise.flag

theorem Nest.still (h' : b.Nest a s t v' w p' q')
    (g : c.Leeward G')
    {f : ∀ e, Tape (x.machine m) (stack e v.box p.val.box) (stack e v'.box p'.val.box)}
    (u : Ribbon U G' f) :
    Carry (h.flag c d) (h'.flag c d)
      (a.tube.stroke (toll (f _) w)) ((a.tube.dial t.batch).across d (f _) w) :=
  Raise.flag_ribbon _ _ c.valid.uses c.live.uses g.1 g.2 u

theorem Nest.moving_flag (h' : b.Nest a s t v w' p q')
    (g : c.Leeward G') {f : Shoot _ w w'} (u : f.tape.Uses U G') :
    Carry (h.flag c d) (h'.flag c d)
      (a.tube.stroke (haul _ f)) ((a.tube.dial t.batch).along d _ f) :=
  Raise.flag_along _ _ (stackRoad_uses c.valid.uses _ _) c.live.uses g.1 g.2 u
