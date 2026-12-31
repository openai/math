module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Shuttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stop

/-! Static-axis belt motions on seeds and tester packets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
variable {x : Wharf K I Z}
variable {a b : x.Grain} {p q : x.Parcel}

variable (x) in
abbrev Tester (p q : x.Parcel) := Tape x.M p.val.box q.val.box

abbrev bend (f : Shoot x.M a b) (p : x.Parcel) : x.Belt a p b p :=
  fun t => (f.tape.wl t).wr _

abbrev arch (a : x.Grain) (f : x.Tester p q) : x.Belt a p a q :=
  fun _ => f.wl _

abbrev lead (f : Shoot x.M a b) (p : x.Parcel) (w : x.Grain) :=
  toll (belt (bend f p)) w

abbrev span (a : x.Grain) (f : x.Tester p q) (w : x.Grain) :=
  toll (belt (arch a f)) w

abbrev fieldZ (x : Wharf K I Z) : Region x.M :=
  fun i => (x.A i).regionSeed ⊔ (x.A i).regionTest

abbrev gardenZ (x : Wharf K I Z) : Region x.M :=
  fun i => (x.B i).regionSeed

abbrev Runs (x : Wharf K I Z) {w w' : x.Grain} (f : Shoot x.M w w') :=
  f.tape.Uses x.U x.gardenZ

abbrev Spins (x : Wharf K I Z) {a p b q} (f : x.Belt a p b q) :=
  Ribbon x.U x.fieldZ f


namespace Buoy
variable {v : x.To H} (z : x.Buoy l v)

abbrev leeS := z.c.Leeward x.fieldZ
abbrev leeT := z.c.Leeward x.gardenZ

variable {z}
theorem roll (e : z.leeS) {f : x.Belt a p b q} (u : x.Spins f) : z.Rolls f := ⟨_,e,u⟩

theorem move (e : z.leeT) {f : Shoot x.M a b} (u : x.Runs f) : z.Moves f := ⟨_,e,u⟩
end Buoy

theorem spins_bend (p : x.Parcel) {f : Shoot x.M a b}
    (h : (garden (x.yr.resize x.A) x.U x.F x.m).Legal f) :
    x.Spins (bend f p) :=
  ribbon_seed (((shoot_uses f).mpr h.supports).mono (Eventually.of_forall fun _ => le_sup_left)) _

theorem spins_arch (a : x.Grain) {f : x.Tester p q}
    (h : f.Uses x.U fun i => (x.A i).regionTest) :
    x.Spins (arch a f) :=
  ribbon_test (h.mono (Eventually.of_forall fun _ => le_sup_right)) _

theorem runs {f : Shoot x.M a b}
    (h : (garden (x.yr.resize x.B) x.U x.G x.m).Legal f) :
    x.Runs f :=
  (shoot_uses f).mpr h.supports

