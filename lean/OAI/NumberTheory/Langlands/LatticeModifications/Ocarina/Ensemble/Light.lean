module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Air
public import OAI.NumberTheory.Langlands.PerformanceAnnual
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light

/-! # The amber beam intertwines strictly -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Ensemble

open PIT
open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {I : Type} {p : I → Film} (w : Ensemble p N)

def short : Annual (fun i => (p i).Short) N where
  t i := (w i).short
  scales i a := (w i).short_scales a

variable (U : UFrame I) [Serre.Available.{0}]

local notation "T" => w.short.stage U
local notation "R" => w.radio U
local notation "bL" => light U p

theorem light_tune (X : (amber U p).C) {a b} (f : Mor a b) :
    (bL).map ((T).map (aid X) f) = ((R).tune f).app (bL X) := by
  erw [Seasons.stage_map_aid, light_map]
  rfl

theorem light_unit (X : (amber U p).C) :
    (bL).map ((T).unit X).hom = (R).unit.app (bL X) := by
  erw [Seasons.stage_unit, light_map]
  rfl

theorem light_join (X : (amber U p).C) (a b) :
    (bL).map ((T).assoc X a b).hom = ((R).join a b).app (bL X) := by
  erw [Seasons.stage_assoc, light_map]
  rfl

theorem light_key (a) {X Y : (amber U p).C} (f : Mor X Y) :
    (bL).map ((T).map f (aid a)) = ((R).atKey a).map ((bL).map f) := by
  apply Eq.trans (Mor.seq_aid _).symm
  refine Eq.trans ?_ (Mor.aid_seq _)
  refine (resin U p).natural (((T).right a).seq bL) ((bL).seq ((R).atKey a))
    (fun _ => aid _) ?_ f
  intro X Y g
  erw [Mor.seq_aid, Mor.aid_seq]
  change (bL).map ((T).map _ (aid a)) = ((R).atKey a).map ((bL).map _)
  erw [Seasons.stage_map, light_map, light_map, key_map]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Ensemble
