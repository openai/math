/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Test
public import OAI.NumberTheory.RankCircuits.Dynamo.Footprint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Template

open Classical in
/-- Clipped residue conductance. -/
def payment (e : Template) (r : ℝˢ) (v : Site) :=
  if e.On v then topS.res' (min 3 (max 0 (e.weight r v))) (by trop) else 0

@[legal] theorem legal_payment : Legal payment := by unfold payment; legal

@[trop_trigger payment]
theorem payment_bounds (e r v) : 0 ≤ payment e r v ∧ payment e r v ≤ 3 := by
  unfold payment Scale.res'; split <;> rtrop

variable {e : Template} {v : Site} {r : ℝˢ}

theorem payment_off (k : ¬ e.On v) : e.payment r v = 0 := by simp [payment,k]

namespace Good
variable (h : e.Good)
include h


theorem weight (d : Damp r) (t : e.On v) : 0 ≤ e.weight r v ∧ e.weight r v ≤ 3 := by
  have a : 0 ≤ r ^ depthMax := by
    have b := d.1; standardize with b; exact pow_nonneg b _
  trop [h.weight_est t d]

theorem payment_on (d : Damp r) (t : e.On v) : e.payment r v = ρ (e.weight r v) := by
  have b := h.weight d t
  simp [payment,t,Scale.res',max_eq_right b.1,min_eq_right b.2]

end Good

/-- All positive conductances are visible, circuit sizes affordable
at precision s. -/
structure Reversible (e : Template) (r : ℝˢ) (s : 𝕜) : Prop where
  good : e.Good
  damp : Damp r
  scale : ρ (Q 2) ≼ₐ[s] 1
  visible {v : Site} : e.On v → 1 ≼ₐ[s] e.payment r v

theorem Good.reversible (h : e.Good) (i : ℕ) (hi : 4 ≤ i) {s : 𝕜}
    (m : topS.Mod (Q (i+1))) (p : ρ (Q (i+1)) ≼ₐ[s] 1) :
    e.Reversible (1/Q i) s := by
  have d : Damp (1 / Q i) := ⟨by trop,
    one_div_le_one_div_of_le (Q_pos _) (Q_strictMono.monotone hi)⟩
  refine ⟨h,d,by rtrop [Q_gap (show 2 < i+1 by omega)], ?_⟩
  intro v t
  rw [h.payment_on d t]
  rtrop [h.weight d t,h.weight_lower t i hi]

end Template
end OAI.NumberTheory.RankCircuits.Dynamo
