module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSector
public import OAI.NumberTheory.Langlands.BranchPlay

/-!
# Sending into a faster receiver

Sector-stop transport: across a branch, lifting the source stop;
then walking to a faster destination. Before sampling.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Travel _root_.CategoryTheory Emission
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Theme I} {T : Theme J}

abbrev Theme.Pad.roll (i : S.Pad U) (b : U.Branch V) (n : T.Records) : T.Pad V :=
  ⟨i.pal, i.tempo.roll b, i.name, n⟩

namespace Emission

variable {x : Years K S} {y : Years K T} {b : U.Branch V}
variable (D : Depot K) (k : Shift x b y) (B : T.Patch) (g F : Face)

structure Shift.Boarded (i : S.Pad U) (n : T.Records) : Prop where
  ok : B.OK {(i.roll b n).card} n
  links : k.Links i.data n

def Shift.board (i : S.Pad U) : T.Records :=
  Classical.epsilon (k.Boarded B i)

abbrev Depot.hub (x : Years K S) (g : Face) (i : S.Pad U) :=
  (D.fleet U x).hall g i.data

abbrev Depot.walk (x : Years K S) (A : S.Patch) (g F : Face) (i j : S.Pad U) :
    (D.hub x g i).C ⟶ (D.hub x g j).C :=
  A.walk (D.fleet U x).tram g F i j

def Depot.dispatch (i : S.Pad U) (j : T.Pad V) :
    (D.hub x g i).C ⟶ (D.hub y g j).C :=
  (D.send k).move g i.data (k.board B i) ≫ D.walk y B g F (i.roll b (k.board B i)) j

end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
