module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll

/-! One fare docket. -/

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



variable (b a s t v p w q) in
structure Nest : Prop where
  static : lx (cost (x := x.resize A) v p)
  seed : a.tube.seed w
  moving : ∀ᶠ i in l, ly (a.cost w i) ∧ q i = cost (x := x.resize A) v p + a.cost w i
  stamps : b.Stamped s t
  here : Landing (x := x.resize A) s v p
  there : ∀ᶠ i in l, Landing (x := x.resize B) t w (a.tick i)

variable (h : b.Nest a s t v w p q)
include h

theorem Nest.reset :
    b.Nest a (permanent x U F m) (permanent x U G m) v w p q :=
  ⟨h.static,h.seed,h.moving,b.stamped,b.left.reset h.here.grow h.here.white,
    h.there.mono fun _ k => b.right.reset k.grow k.white⟩

theorem Nest.wallet (e : a.via.Exact) :
    (b.cove e).Wallet (cost (x := x.resize A) v p) (a.cost w) q s.mark t.mark
      (pile (x := x.resize A) s v p) ((a.tube.dial t.batch).fare w) where
  sync := h.stamps.sync
  here := (b.left.flight h.stamps.left h.here).froth
  there := h.there.mono fun _ k => (b.right.flight h.stamps.right k).froth
  sum := h.moving.mono fun _ k => ⟨k.2,k.2 ▸ b.add h.static k.1⟩

