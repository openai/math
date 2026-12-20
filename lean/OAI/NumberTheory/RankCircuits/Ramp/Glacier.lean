module
-- OAI.NumberTheory.EllipticRank: remove old class declarations; raise glacier scale

public import OAI.NumberTheory.RankCircuits.Ramp.Start
public import OAI.NumberTheory.RankCircuits.Marker.Magnitude

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

@[trop_unfold] abbrev glacierS := Scale.of (expU 999)

variable {E : EC.Env} {n : ℕˢ}

@[internal] def saltCost (σ : ℝˢ) (x y : HZMod n) : ℝˢ :=
  (center (y-x) / σ)^2

/-- Scalar Gaussian. -/
@[internal] def salt [NeZero n] (x : Packet E ⟶ᵢ HZMod n) (σ : ℝˢ) :
    HChannel (Packet E) :=
  hot (opack fun p => opack (saltCost σ (x p)))

@[internal] def crust (x : Packet E ⟶ᵢ HZMod n) (h : ℕˢ) : Packet E ⟶ᵢ ℕˢ :=
  ★(fun p => (x p).val / h)

end OAI.NumberTheory.RankCircuits.Ramp
