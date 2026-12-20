module
-- OAI.NumberTheory.EllipticRank: sparse legality, new trial order, adopt Armory.

public import OAI.NumberTheory.RankCircuits.Ramp.Start
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Armory
public import OAI.NumberTheory.RankCircuits.Hearth.Fuel
public import OAI.NumberTheory.RankCircuits.Freeze.Frames

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

open Hearth

variable {E : EC.Env}

@[internal] def listenKeys (a : Schema E) (o : ReadPerm E) (r : Row) (t : ℝˢ) :
    Keys E :=
  opack fun n =>
    HChannel.pull (listener E r (chartArm a r) t (stamp n)) (opack fun p => o p)

theorem listenKeys_val (a : Schema E) (o : ReadPerm E) (r : Row) (t) (n) :
    listenKeys a o r t n =
      HChannel.pull (listener E r (chartArm a r) t (stamp n)) (opack fun p => o p) :=
  by standardize; rfl

open Classical in
/-- Letters on the inactive rows (after read permutation). -/
@[internal] def passive (o : ReadPerm E) (f : Fuel) : Packet E ⟶ᵢ Letters E :=
  ★[x:=allLetters o](fun p r => if ∃ t, f.Has r t then 0 else x p r)

open Classical in
theorem passive_val (o : ReadPerm E) (f) (p r) :
    letter E (passive o f p) r = if f.Uses r then 0 else letter E (letters (o p)) r := by
  standardize; rfl

open Classical in
@[internal] def activeKeys (a : Schema E) (o : ReadPerm E) (f : Fuel) : Keys E :=
  let k := listenKeys a o f.firstRow f.firstTime
  if f.Multiple then jointKeys k (listenKeys a o f.lastRow f.lastTime) else k

theorem active_one (a : Schema E) (o : ReadPerm E) (r t) :
    activeKeys a o (.one r t) = listenKeys a o r t := by simp [activeKeys]

theorem active_pair (a : Schema E) (o : ReadPerm E) (r t s u) :
    activeKeys a o (.pair r t s u) =
    jointKeys (listenKeys a o r t) (listenKeys a o s u) := by simp [activeKeys]

/-- Trial keys (used downstream with snapped times). Backdrop on
codon and passive letters paired with listeners on the active rows,
using data after read permutation. -/
@[internal] def trialKeys (a : Schema E) (f : Fuel) (b : Tile) (o : ReadPerm E) : Keys E :=
  jointKeys (jointKeys (beaconKeys (frame b) o) (reads (passive o f))) (activeKeys a o f)

end OAI.NumberTheory.RankCircuits.Ramp
