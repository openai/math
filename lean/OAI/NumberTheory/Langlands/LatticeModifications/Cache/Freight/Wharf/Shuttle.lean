module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Buoy.Nest.WharfNest

/-! Movements of a flag at one nest -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
variable {x : Wharf K I Z} {v : x.To H} (z : x.Buoy l v)
variable {a b w n : x.Grain} {p q : x.Parcel} {d : Bool}

variable (x) in
abbrev Belt (a : x.Grain) (p : x.Parcel) (b : x.Grain) (q : x.Parcel) :=
  ∀ t, Tape x.M (stack t a.box p.val.box) (stack t b.box q.val.box)

abbrev belt (f : x.Belt a p b q) := f (permanent x.yr x.U x.F x.m).batch

namespace Buoy
abbrev belt' (f : x.Belt a p b q) := f z.score.stamp.batch

def Rolls (f : x.Belt a p b q) := ∃ R, z.c.Leeward R ∧ Ribbon x.U R f
def Moves (f : Shoot x.M w n) := ∃ R, z.c.Leeward R ∧ f.tape.Uses x.U R

variable {z} (h : z.Nest d a p w)

theorem Nest.belt (j : z.Nest d b q w) {f : x.Belt a p b q} (u : z.Rolls f) :
    Carry h.banner j.banner (z.base.stroke (toll (belt f) w))
      (z.ovr.across d (z.belt' f) w) :=
  let ⟨_,m,g⟩ := u
  h.still z.c j m g

theorem Nest.fly (j : z.Nest d a p n) {f} (u : z.Moves f) :
    Carry h.banner j.banner (z.base.stroke (haul _ f)) (z.ovr.along d _ f) :=
  let ⟨_,m,g⟩ := u
  h.moving_flag z.c j m g

