module
public import OAI.NumberTheory.RankCircuits.Dynamo.Sequential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] def smallCap := Q 10000

@[internal] def smallClamp (x : ℝˢ) := max (-smallCap) (min x smallCap)

/-- A globally legal version of ρ. Used on small numbers
(far within the cutoff). -/
def readout (x : ℝˢ) := topS.res' (smallClamp x) (by unfold smallClamp; trop)

@[legal] theorem legal_readout : Legal readout := by unfold readout; legal

@[trop_trigger readout] theorem readout_eq {x} (m : |x| ≤ smallCap) :
    readout x = ρ x := by
  rw [readout,Scale.res',smallClamp,min_eq_left (by trop),max_eq_right (by trop)]

@[trop_unfold] abbrev rn (i : ℕˢ) := readout i

@[legal] theorem legal_rn : Legal rn := by unfold rn; legal

end OAI.NumberTheory.RankCircuits.Dynamo
