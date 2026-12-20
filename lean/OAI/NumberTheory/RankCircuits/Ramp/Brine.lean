module
-- OAI.NumberTheory.EllipticRank: trim for new geometry, sparse legality.

public import OAI.NumberTheory.RankCircuits.Ramp.Icicle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {E : EC.Env} {n : ℕˢ} [NeZero n]

/-- Scalar lane listener over leaf stamps for precision `p`. -/
@[internal] def brine (x : Packet E ⟶ᵢ HZMod n) (p : ℝˢ) : Keys E :=
  opack fun u => salt x (widthSD n (p-stamp u))

theorem brine_val (x : Packet E ⟶ᵢ HZMod n) (p : ℝˢ) (u : ℕˢ) :
    brine x p u = salt x (widthSD n (p-stamp u)) :=
  by standardize; rfl

@[trop_unfold] def Middle (E : EC.Env) (h : ℕˢ) (p : ℝˢ) :=
  4*W ≤ p ∧ p ≤ h * bitMass E - 2*W

theorem Middle.interior {p h} (a : Middle E h p) (u) :
    Interior E h (p-stamp u) := by trop [stamp_bounds u]

end OAI.NumberTheory.RankCircuits.Ramp
