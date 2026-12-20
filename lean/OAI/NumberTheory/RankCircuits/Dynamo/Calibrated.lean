module
public import OAI.NumberTheory.RankCircuits.Dynamo.Calibrate
public import OAI.NumberTheory.RankCircuits.Dynamo.Sensitivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


variable {s t : ℝˢ}

theorem tick_sensitivity (bs : |s| ≤ horizon) (bt : |t| ≤ horizon) (e : |t-s| ≤ tick) :
    v.arcD t s ≺ 1/uR^6000 := by
  have q : v.arcD t s^2 ≤ ρ tick * ρ (W^7) :=
    (v.session final_good (t:=t) (by trop)).clock_d
      (v.session final_good (t:=s) (by trop))
      (ClockClose.one v.row e (by trop)) _
  unfold uR; rtrop only [q,sq_nonneg (v.arcD t s)] -- unfold

namespace Attentive
variable {v} (p : v.Attentive)
include p

private theorem discrete (n : ℕˢ) (b : n*tick ≼ 1) :
    v.arcD 0 (n*tick)^2 - ρ (n*tick)^2 * v.pace ≺ 1/uR^1841 := by
  have m : ρ n * hR ≼ 1 := by
    unfold hR; rtrop
  trop only [m,p.grid_est n (by trop),p.pace]


private theorem positive (a : 0 ≤ t) (b : t ≼ 1) :
    v.arcD 0 t^2 - ρ t^2 * v.pace ≺ 1/uR^1841 := by
  obtain ⟨n,e⟩ : ∃ n : ℕˢ, |t-n*tick| ≤ tick := by
    refine ⟨hnfloor (t/tick),?_⟩
    xtrop +cash
  have c : n*tick ≼ 1 := by trop
  have d : |v.arcD 0 t - v.arcD 0 (n*tick)| ≤ v.arcD t (n*tick) := by
    rw [v.arcD_comm 0 t,v.arcD_comm 0]
    exact Pt.abs_d_sub ..
  have u := v.tick_sensitivity (by trop) (by trop) e
  have z : ρ t - ρ (n*tick) ≺ 1/uR^6000 ∧ ρ t ≼ 1 := by
    unfold uR; rtrop

  have g := p.discrete n c
  have m : v.arcD 0 (n*tick) ≼ 1 := by trop only [z,g,p.pace]
  have i : v.arcD 0 t^2 - v.arcD 0 (n*tick)^2 ≺ 1/uR^6000 := by
    rw [sq_sub_sq]
    trop only [m,d,u]
  have j : ρ t^2 * v.pace - ρ (n*tick)^2 * v.pace ≺ 1/uR^6000 := by
    rw [← sub_mul,sq_sub_sq]
    trop only [z,p.pace]
  trop only [g,i,j]


theorem germ (bs : |s| ≤ horizon) (bt : |t| ≤ horizon) (b : t-s ≼ 1) :
    v.arcD s t ^ 2 - ρ (t-s) ^ 2 * v.pace ≺ 1/uR^1841 := by
  have eq : v.arcD s t =ₐ[uR] v.arcD 0 |t-s| := by
    rcases le_total s t with l|l
    · exact p.1.spacing bs bt (by trop) (by trop) (by trop)
    rw [v.arcD_comm s t]
    exact p.1.spacing bt bs (by trop) (by trop) (by trop)
  have g := p.positive (t:=|t-s|) (by trop) (by trop)
  rw [show ρ |t-s| = |ρ (t-s)| from by xrtrop,sq_abs] at g
  have m : ρ (t-s) ≼ 1 := by rtrop
  xtrop only [m,g,eq,p.pace]

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
