module
-- OAI.NumberTheory.EllipticRank: trim to listen APIs.

public import OAI.NumberTheory.RankCircuits.Ramp.Boil
public import OAI.NumberTheory.RankCircuits.Ramp.Trial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {E : EC.Env}

theorem listen_boil (a : Schema E) (o : ReadPerm E) (r : Row) (t n) :
    listenKeys a o r t n =
      boil (fun p => rowCost E r (chartArm a r) t (stamp n) (o p)) := by
  standardize; rfl

theorem rowCost_identical (r : Row) (a : Arm E (rowLevel r)) (t s)
    {x y : Packet E} (h : letter E (letters x) r = letter E (letters y) r) :
    rowCost E r a t s x = rowCost E r a t s y := by
  funext z
  unfold rowCost
  rw [show shadow E r a x z = shadow E r a y z by
    standardize with h; rw [h]]

theorem listen_identical (a : Schema E) {o d : ReadPerm E} (r : Row)
    (h : ∀ p, letter E (letters (o p)) r = letter E (letters (d p)) r) (t) :
    listenKeys a o r t = listenKeys a d r t := by
  apply arr_ext; intro n
  rw [listen_boil,listen_boil]
  exact congrArg boil (funext fun p => rowCost_identical r _ _ _ (h p))

end OAI.NumberTheory.RankCircuits.Ramp
