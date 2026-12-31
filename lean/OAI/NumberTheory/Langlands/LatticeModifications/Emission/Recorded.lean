module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.SendOff


public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop

/-!
# Recording a clipping session
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {L : Type} {W : UFrame L} {H H' : L → Type}
variable {Z : ∀ i, UFrame (H i)} {Z' : ∀ i, UFrame (H' i)}

variable (c : Seal.Mode) (π : (W.bind Z).Reindex U) (x : Years K S) (F : Face) (m : S.Records)

@[instance_reducible]
def Years.footage (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records) :
    (x.lot U F m).Footage W π.piece :=
  ⟨(x.clips π F m).row⟩

structure Recorded : Prop where
  valid : (x.clips π F m).Valid
  sampled : (x.clips π F m).Emulates (eff := F.plainHead.eff)
    (x.venue U c F m) (x.repeatBook π F m c)
    ((x.scene U F m).gen c) (x.clipRows π F m c) ((bareDepot K c).scan x π F m)

abbrev Joint :=
  (x.scene U F m).Dense c ((x.footage π F m).toSeed F.plainHead.eff)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
