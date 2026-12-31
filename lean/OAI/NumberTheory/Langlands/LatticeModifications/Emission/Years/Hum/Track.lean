module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hum
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.RegaliaBooth

/-!
# The rail of a bare year
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open DG _root_.CategoryTheory Lab
open Supply
variable {K : Ac.{0}} [Tensor K]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J}
    {x : Years K S} {y : Years K T} {k : TFun N K}
    [Serre.Available.{0}]

namespace Years.Hum

/-- Choice-free actors and calibrated directions. -/
abbrev rail (h : x.Hum k) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records) :
    (x.venue U c F m).Rail N where
  host := (x.stage U).Patron h.cart F m c
  staffed _ t := t.staffed
  festive _ t := t.carnival.toFestive

abbrev pad (h : x.Hum k) (c : Seal.Mode) (F : Face) (i : S.Pad U) :
    ((bareDepot K c).hub x F i).Rail N :=
  h.rail U c F i.data

omit [Serre.Available] in
lemma pull (h : x.Hum k) (j : J → I) : (x.pull j).Hum k :=
  fun _ => h _

end Years.Hum
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
