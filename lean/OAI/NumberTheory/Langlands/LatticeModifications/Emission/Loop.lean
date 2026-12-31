module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reunion
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback

/-!
Second run of the same campaign, at accelerated tempo.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission _root_.CategoryTheory Filter

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}
variable {I : Type} {U : UFrame I}

namespace Emission.Loop

abbrev two (U : UFrame I) := U.bindConst U

abbrev slow (U : UFrame I) : (two U).Reindex U :=
  (U.leftPlayback (fun _ => U)).r
abbrev fast (U : UFrame I) : (two U).Reindex U :=
  (U.rightPlayback U).r

abbrev years (y : Year K S) (I : Type) : Years K (S.theme I) := fun _ => y

abbrev patch (A : S.Request) (I : Type) : (S.theme I).Patch := fun _ => A

abbrev left (i : (S.theme I).Pad U) :=
  i.piece (slow U) (i.tempo.left fun _ => U)
abbrev right (i : (S.theme I).Pad U) :=
  i.piece (fast U) (i.tempo.right U)

end Emission.Loop

open Emission.Loop

def Emission.Depot.accel (D : Depot K) (y : Year K S) (A : S.Request)
    (c F : Face) (i : (S.theme I).Pad U) :
    let V := D.hub (years y I) c i
    V.C ⟶ (Lab.Catalog.family U (fun _ => V)).book.C :=
  D.echo (years y I) (slow U) c i.data ≫
    D.walk (years y _) (patch A _) c F (left i) (right i) ≫
    D.scan (years y _) (.id _) c (right i).data

end OAI.NumberTheory.Langlands.LatticeModifications
