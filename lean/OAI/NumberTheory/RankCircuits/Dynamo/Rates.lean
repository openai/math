module
public import OAI.NumberTheory.RankCircuits.Dynamo.Bowl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] def drop : ℝˢ := slack^2/base^2

@[internal] def rateH (i : ℕˢ) : ℝˢ := U^908 * drop^i

theorem rateH_bounds (i) : 0 ≤ rateH i ∧ rateH i ≤ U^908 := by
  have a : 0 ≤ drop := by trop
  have b : drop ≤ 1 := by trop
  have c : 0 ≤ drop^i ∧ drop^i ≤ 1 := by
    standardize with a b
    exact ⟨pow_nonneg a _,pow_le_one₀ a b⟩
  unfold rateH; xtrop

theorem rateH_succ (i) : rateH (i+1) = rateH i * drop := by
  unfold rateH; standardize; rw [mul_assoc,← pow_succ _ i]

/-- At the last scale, rate is well below spring. -/
theorem rateH_last : rateH rounds ≺ spring/U^12 := by
  have b : base^rounds = (spanN:ℝˢ) := by
    rw [← pow_rounds]
    unfold base; standardize; norm_cast
  have s : (slack^rounds)^65536 = (spanN:ℝˢ) := by
    rw [← b, ← slack_pow.2]
    standardize; rw [← pow_mul, mul_comm,pow_mul]
  have d : drop^rounds = (slack^rounds)^2/(base^rounds)^2 := by
    unfold drop; standardize; rw [div_pow]
    simp only [sq,mul_pow]
  unfold rateH; rw [d,b]
  trop

def rate (i) := readout (rateH i)

@[legal] theorem legal_rate : Legal rate := by unfold rate; legal

theorem rate_eq (i) : rate i = ρ (rateH i) :=
  readout_eq (by trop [rateH_bounds i])

theorem rate_bounds (i) : 0 ≤ rate i ∧ rate i ≤ ρ (U^908) := by
  rw [rate_eq]; rtrop [rateH_bounds i]

theorem rate_zero : rate 0 = ρ (U^908) := by
  rw [rate_eq]; congr 1; unfold rateH; standardize; simp

theorem rate_last : rate rounds ≺ ρ (spring/U^12) := by
  rw [rate_eq]
  xrtrop [rateH_last]

theorem rate_succ (i) : rate (i+1) = rate i * ρ drop := by
  rw [rate_eq,rateH_succ,rate_eq,Scale.res_mul (by trop [rateH_bounds i]) (by trop)]

/-- Includes boundary cushion. -/
def goal (i : ℕˢ) (t : ℝˢ) := rate i + snow t

@[legal] theorem legal_goal : Legal goal := by unfold goal; legal

theorem envelope_goal (i) : Envelope (goal i) :=
  envelope_snow.add (rate_bounds i).1

theorem goal_decay (i) {t} (a : Here t) :
    pull * goal i t ≺ goal (i+1) t := by
  have q : pull ≺ ρ drop ∧ 0 < ρ drop := by rtrop
  unfold goal
  trop [rate_succ i,(rate_bounds i).1,envelope_snow.pos a,p_est]

theorem goal_small (i) {t} (b : |t| ≤ 2*horizon) :
    goal i t ≤ 2*ρ (U^908) := by
  unfold goal; xrtrop [rate_bounds i,snow_small b]

theorem goal_last {t} (b : |t| ≤ 2*horizon) :
    goal rounds t ≤ ρ (spring/U^12) := by
  unfold goal; rtrop [rate_last,snow_small b]

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
