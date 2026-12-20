module
public import OAI.NumberTheory.RankCircuits.Dynamo.Euler

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/- Versions of fixed calibration constants in the top residue.
Triggers state relations there directly, for convenience. -/

def uR := ρ U

def hR := ρ tick

def τ := ρ spring

@[trop_unfold] def thinFraction : ℝˢ := 1/W^2

def zR := ρ thinFraction

@[trop_unfold] def delta : ℝˢ := 1/W^500

def δ := ρ delta

@[trop_trigger uR] theorem uR_large : 0 < uR ∧ 1 ≺ uR := by
  unfold uR; rtrop

@[trop_trigger hR] theorem hR_ord :
    0 < hR ∧ hR ≼ 1/uR^20480 ∧ 1/uR^20480 ≼ hR := by
  unfold hR uR; xrtrop

@[trop_trigger τ] theorem τ_ord :
    0 < τ ∧ τ ≼ hR^2/uR^922 ∧ hR^2/uR^922 ≼ τ := by
  unfold hR uR τ; xrtrop

@[trop_trigger zR] theorem zR_ord :
    0 < zR ∧ zR ≼ 1/uR^2048 ∧ 1/uR^2048 ≼ zR := by
  unfold zR uR; xrtrop

@[trop_trigger δ] theorem δ_ord :
    0 < δ ∧ δ ≼ 1/uR^512000 ∧ 1/uR^512000 ≼ δ := by
  unfold δ uR; xrtrop


theorem drift_tick : drift*hR - τ ≺ τ := by
  have eq : 2*τ*rn spanN = hR := by
    have q : 2*spring*(spanN:ℝˢ) = tick := by
      unfold spring
      xtrop [span_tick]
    xrtrop [q] unfold [τ,hR]
  xtrop [drift_short]

theorem cold_taylor {s : ℝˢ} (b : |s| ≤ 1) :
    |cold s - 1 + ρ s| ≤ ρ s ^ 2 := by
  have a : |hexp (-s) - 1 + s| ≤ s ^ 2 := by
    standardize with b
    simpa using Real.abs_exp_sub_one_sub_id_le (x := -s) (by simpa)
  unfold cold; xrtrop
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
