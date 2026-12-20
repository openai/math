module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Stamp
public import OAI.NumberTheory.RankCircuits.LT.Finite.Reach
public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place
variable (v : Place K)

/-- Fill in unused places with the characteristic polynomial of 1. -/
def plate (z : v.F × v.F) : Ade K × Ade K :=
  (v.post z.1 + v.post 0, v.post z.2)

@[fun_prop] lemma plate_cont : Continuous v.plate := by unfold plate; fun_prop

lemma plate_traceDet (x : GL2 v.F) :
    v.plate (traceDet x) = traceDet (v.postG x) := by
  simp only [traceDet, plate, postG_a, postG_d, det_postG]
  refine Prod.ext (Ade.ext_place fun w => ?_) rfl
  by_cases hw : w = v
  · subst w; simp
  · simp [read_post_of_ne hw]

lemma read_plate (z : v.F × v.F) :
    Prod.map v.read v.read (v.plate z) = z := by simp [plate]

end Place

namespace Flight

variable (t : Flight K L) {r : Row} {v : Spot K r} {w : Spot L r}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

lemma castUp_post (x : GL2 w.F) :
    t.castUp (w.place.postG x) =
      w.place.plate (stamp (t.localJob h hs) t.d x) := by
  rw [castUp, stamp, Place.plate_traceDet,
    map_bfold _ (τ := Ade.mapG t.job)
      (fun y => (Spot.mapG_post_endo t.job (t.nonsplit_job h hs) y).symm)]

include hs in
lemma castDown_post (x : GL2 v.F) :
    t.castDown (v.place.postG x) =
      w.place.plate (traceDet (Spot.mapG t.i h x)) := by
  rw [castDown, Place.plate_traceDet, Spot.mapG_post_unique t.i h
    (fun _ => t.nonsplit_unique h hs)]

lemma matches_nonsplit {A : Amp (GL2 w.F)} {B : Amp (GL2 v.F)}
    (eq : A.push (stamp (t.localJob h hs) t.d) =
       B.push (fun x => traceDet (Spot.mapG t.i h x))) :
    t.Matches (A.push w.place.postG) (B.push v.place.postG) := by
  have H := congrArg (Amp.push w.place.plate) eq
  rw [Amp.push_push _ (by fun_prop) w.place.plate_cont,
    Amp.push_push _ (by fun_prop) w.place.plate_cont] at H
  rw [Matches,
    Amp.push_push _ w.place.continuous_postG t.continuous_castUp,
    Amp.push_push _ v.place.continuous_postG t.continuous_castDown]
  simp_rw [t.castUp_post h hs, t.castDown_post h hs]
  exact H

end Flight

end OAI.NumberTheory.RankCircuits.LT
