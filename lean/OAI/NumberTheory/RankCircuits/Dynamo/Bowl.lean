module
public import OAI.NumberTheory.RankCircuits.Dynamo.Envelope
public import OAI.NumberTheory.RankCircuits.Dynamo.Overlap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_trigger pull] theorem p_est : 0 < pull ∧ pull ≺ (1:𝕜) := by rtrop
-- for cash
theorem p_bounds : 0 ≤ pull ∧ pull ≤ 1 := by rtrop

def coord (i j : ℕˢ) := rn j / rn (len i) - 1/2
def bowl (i j : ℕˢ) := 8 + 100*coord i j ^ 2

@[legal] theorem legal_bowl (i) : Legal (bowl i) := by
  unfold bowl coord; simp_rw [div_eq_mul_inv]; legal

variable {i j : ℕˢ}

theorem coord_in (k : j ≤ len i) : |coord i j| ≤ 1/2 := by
  unfold coord
  have h : 0 ≤ rn j ∧ rn j ≤ rn (len i) ∧ 0 < rn (len i) := by xrtrop +cash
  cash

theorem bowl_bounds (k : j ≤ len i) : 8 ≤ bowl i j ∧ bowl i j ≤ 33 := by
  unfold bowl; xtrop [coord_in k,1/2 - coord i j,1/2 + coord i j]

theorem bowl_center (i) : ∃ j, j ≤ len i ∧ bowl i j = 8 := by
  refine ⟨baseN ^ (rounds-i),?_⟩
  have e := len_eq i
  have h : coord i (baseN^(rounds-i)) = 0 := by unfold coord; xrtrop +cash
  exact ⟨by xrtrop +cash, by simp [bowl,h]⟩

private theorem ratio (h : i < rounds) :
    base * (len (i+1):ℝˢ) = len i := by
  rw [← len_succ h,← baseN_cast]
  push_cast; rfl

theorem bowl_deep (h : i < rounds) (k : j ≤ len i) (m : bowl i j ≤ 11) :
    len (i+1) ≤ j ∧ j + len (i+1) ≤ len i := by
  have c : |coord i j| ≤ 1/4 := by unfold bowl at m; cash
  unfold coord at c
  have n : (len (i+1):ℝˢ) ≺ (len i:ℝˢ) := by trop only [ratio h]
  have b : rn (len i) ≤ 4*rn j ∧ 4*rn j ≤ 3*rn (len i) := by
    xtrop [show 0 < rn (len i) by xrtrop]
  xrtrop +cash only [b,n,k]

theorem shrink (h : i < rounds) :
    (rn (len (i+1)) / rn (len i))^2 ≺ pull := by
  have eq : ρ base * rn (len (i+1)) = rn (len i) := by
    rw [rn,rn,readout_eq (by trop),readout_eq (by trop),
        ← Scale.res_mul (by trop) (by trop), ratio h]
  have p0 : 1 ≺ pull * ρ base ^ 2 := by unfold pull; rtrop
  trop only [eq,p0]

def tilt (i j) := 200*coord i j / rn (len i)

private theorem tangent (h : i < rounds) (_k : j ≤ len i)
    {l} (g : l ≤ len i) (n : |rn l - rn j| ≤ rn (len (i+1))) :
    bowl i l * (1 + pull^2) ≤ bowl i j + pull/2 + tilt i j * (rn l - rn j) := by
  have t : bowl i l = bowl i j + tilt i j * (rn l - rn j) +
      100*((rn l - rn j)/rn (len i))^2 := by
    unfold tilt bowl coord
    ring
  xtrop [bowl_bounds g, shrink h, p_est]

theorem bowl_across (h : i < rounds) (k : j ≤ len i)
    {a b d x y} (c : Across a b d x y)
    (short : a+b ≤ len (i+1)) (l : a ≤ j) (r : j+b ≤ len i)
    {D M} (pos : 0 < D)
    (left : x ≤ bowl i (j-a) * ((1 + pull^2)*D) + M)
    (right : y ≤ bowl i (j+b) * ((1 + pull^2)*D) + M) :
    d ≤ (bowl i j + pull)*D + M := by
  have num : 0 ≤ rn a ∧ 0 ≤ rn b ∧ rn a + rn b ≤ rn (len (i+1)) := by
    xrtrop +cash only [short]
  apply le_trans (c ((bowl i j + pull/2)*D + M) (tilt i j * D) _ _)
  · have speed : rn (len i)*drift ≼ 1 := by xrtrop only [drift_bounds]
    have z : 0 < rn (len i) := by xrtrop
    unfold tilt
    xtrop only [pos,num,speed,z,coord_in k,shrink h,p_est]
  · have eq : rn (j-a) - rn j = -rn a := by xrtrop +cash only [l,k]
    have t := tangent h k (show j-a ≤ len i by xrtrop +cash only [k]) (by cash)
    rw [eq] at t
    cash only [t,left,pos]
  have eq : rn (j+b) - rn j = rn b := by xrtrop +cash only [r]
  have t := tangent h k r (by cash)
  rw [eq] at t
  cash only [t,right,pos]

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
