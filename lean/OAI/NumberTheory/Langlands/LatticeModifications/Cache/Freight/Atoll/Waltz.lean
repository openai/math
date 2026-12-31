module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Coast.Shooting
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.RateCard

/-! Surfing rising roads. -/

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
variable {w' : Grain (x.machine m).N}

structure Waltz (a : Flute (x.resize B) U G m l H) (R : Region (x.machine m))
    (w w' : Grain (x.machine m).N) where
  path : Tour (Shoot (x.machine m)) w w'
  orbit : path.Nodes (fun y => a.tube.seed y ∧ w.width = y.width ∧
    rank (x.machine m) U w.box = rank (x.machine m) U y.box)
  rises : path.All fun f => f.Rises U R
  ok (p : Batch (x.machine m).N) : path.All fun f => a.ok (haul p f)

namespace Waltz
variable {R : Region (x.machine m)}
variable (d : Bool) (c : Waltz a R w w')
variable [TowKit] (reg : b.Regular a) (k : Aboard (m.station U G) (x.lamp m))
include k

theorem surf (o : b.Order a v p w) :
    a.tube.Surf d (o.port d reg).manifest (b.box v p) c.path := by
  refine (o.port d reg).surf (o.anchor d reg) ?_ ?_
  · refine (c.orbit.and c.rises).mono ?_
    rintro y z f ⟨⟨⟨yu,yw,yc⟩,⟨zu,zw,zc⟩⟩,rise⟩
    refine (reg.high yu).mono fun i hi => b.edge_t d _ _ _ i ?_
    have h := b.right.shooting a i k (yw.symm.trans zw) (yc.symm.trans zc)
      yu zu (b.wr hi) rise
    rw [← yw] at h
    exact h
  · have h := ((o.port d reg).anchor.port (o.anchor d reg)).trim
    exact (c.orbit.and (c.ok _)).mono fun _ e =>
      ⟨loaded e.1.1.1 h, loaded e.1.2.1 h, e.2⟩

variable [GeneralizedBooleanAlgebra Z] (count : b.Counts)

abbrev slip (o : b.Order a v p w) :
    Slip (b.post a d v p w) (b.post a d v p w') :=
  let h := c.surf d reg k o
  h.slip (o.credits d reg count rfl c.orbit.ends.2.2.1 h.path)

theorem rides {v' p'} (o : b.Order a v p w) (o' : b.Order a v' p' w)
    {R' : Region (x.machine m)} (sep : Apart U R' R)
    {f : Tape _ (b.box v p) (b.box v' p')} (hf : f.Uses U R') :
    (c.slip d reg k count o).Rides (c.slip d reg k count o')
      (toll f w) (toll f w') :=
  (c.surf d reg k o).toll (c.surf d reg k o')
    (c.rises.mono fun g h => (shoot_uses g).mpr h.supported) hf sep
