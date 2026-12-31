module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Farm.Ride

/-!
# Walk calculus on a valid sector
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I : Type} {S : Theme I} {U : UFrame I}
variable (x : Years K S) (β : TempoBand U) (A : S.Patch) (g F : Face)

structure Tracks : Prop where
  valid : ((D.fleet U x).tram.see (fun _ => g)).Valid ((A.sector U g F).zone β)

variable {D x β A g F} {i j z : S.Pad U}

namespace Tracks
variable (t : D.Tracks x β A g F)
include t

lemma eq (hi : A.Fits β g F i) (hj : A.Fits β g F j) (s : i.tempo ≤ j.tempo) :
    D.walk x A g F i j =
      ((D.fleet U x).tram.see (fun _ => g)).travel ((A.sector U g F).zone β) i j :=
  Theme.Farm.ride_eq t.valid hi hj s

lemma id (hi : A.Fits β g F i) : D.walk x A g F i i = 𝟙 _ :=
  (t.eq hi hi le_rfl).trans (t.valid.travel_id hi)

@[reassoc] lemma comp (hi : A.Fits β g F i) (hj : A.Fits β g F j) (hz : A.Fits β g F z)
    (r : i.tempo ≤ j.tempo) (s : j.tempo ≤ z.tempo) :
    D.walk x A g F i j ≫ D.walk x A g F j z = D.walk x A g F i z := by
  rw [t.eq hi hj r, t.eq hj hz s, t.eq hi hz (r.trans s)]
  exact t.valid.travel_comp hi hj hz r s

lemma iso (hi : A.Fits β g F i) (hj : A.Fits β g F j) (e : i.tempo = j.tempo) :
    IsIso (D.walk x A g F i j) :=
  ⟨_, (t.comp hi hj hi e.le e.ge).trans (t.id hi), (t.comp hj hi hj e.ge e.le).trans (t.id hj)⟩

lemma edge {m} (tile : ((A.sector U g F).zone β).Tile i j m) :
    D.walk x A g F i j =
      ((D.fleet U x).tram.see (fun _ => g)).direct i j m :=
  (t.eq tile.src tile.tgt tile.step.1).trans (t.valid.travel_eq tile)

lemma road (hi : A.Fits β g F i) (hj : A.Fits β g F j) (s : i.tempo ≤ j.tempo) :
    ((D.fleet U x).tram.see (fun _ => g)).Road ((A.sector U g F).zone β)
      i j (D.walk x A g F i j) := by
  rw [t.eq hi hj s]
  exact t.valid.road hi hj s

end Tracks
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
