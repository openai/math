module
public import OAI.NumberTheory.RankCircuits.Dynamo.Derivation
public import OAI.NumberTheory.RankCircuits.Polygon.Defect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


private def excess (t : ℝˢ) (c : 𝕜) :=
  v.kin t (v.melt t c) + c*v.loss t (v.melt t c) - v.kmin t - c*v.a t

namespace Attentive

variable {v} (p : v.Attentive) {t : ℝˢ} (b : Midwatch t)
include p b

private theorem ladder (n : ℕ) {c} (l : τ^3 ≤ c) (u : c ≤ τ) (r : c ≤ uR^n * τ^3) :
    max 0 (v.excess t c) ≼ τ^2*(1+v.a t) := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero] at r
    have g := v.melt_upper t (show 0 ≤ c by trop) (v.between t)
    rw [kmin_eq] at g
    unfold excess
    trop [p.1.cost_between b]
  | succ n ih =>
    rw [pow_succ] at r
    let d := min c (uR^n * τ^3)
    have P : 1 ≤ uR^n := one_le_pow₀ (by trop)
    have dc : d ≤ c := min_le_left ..
    have dd : d ≤ uR^n * τ^3 := min_le_right ..
    have dl : τ^3 ≤ d := by unfold d; xtrop
    have cd : c ≤ uR*d := by unfold d; xtrop
    have du := dc.trans u

    have bid := p.bid (p.1.resists_melt b ⟨dl,du⟩)
    have g := v.melt_upper t (show 0 ≤ c by trop) (v.melt t d)
    have k : v.excess t c ≤ v.excess t d +
        (c-d)*(2*τ*(1+v.a t)+(τ/uR^9)^2/d) := by
      unfold excess
      cash only [g,bid,dc]
    trop only [l,u,dl,dc,cd,k,ih dl du dd]

theorem kin_gap :
    v.kin t (v.curve t) - v.kmin t ≼ τ^2*(1+v.a t) := by
  have g := p.ladder b 100000 (c:=τ) (by trop) le_rfl (by trop)
  unfold excess at g
  trop [v.kmin_le t (v.curve t), v.euler' b (v.melt t τ)]

end Attentive

def velocity := v.arcD 0 tick / hR

@[trop_trigger velocity]
theorem velocity_info : 0 ≤ v.velocity ∧ v.velocity^2 = v.pace :=
  ⟨by unfold velocity; trop,rfl⟩

@[trop_unfold] def bend := τ*uR*(1+v.velocity)

namespace Attentive

variable {v} (p : v.Attentive) {t : ℝˢ}

include p

theorem acceleration (b : Midwatch t) :
    Polygon.defect (v.curve (t-tick)) (v.curve t) (v.curve (t+tick)) ≤ v.bend ^ 2 := by
  rw [Polygon.defect,← arcD,← arcD,← arcD,v.arcD_comm (t-tick) t,
    v.arcD_comm (t-tick) (t+tick)]
  have center :
      (v.arcD t (t-tick)^2 + v.arcD t (t+tick)^2)/2 =ₐ[uR]
        2*v.kin t (v.curve t) := by
    rw [kin_center]
    xtrop [p.1.steps b]
  have m : 2*v.kmin t ≤ v.arcD (t+tick) (t-tick)^2/4 := by
    unfold kmin
    cash only [(leanR-1/2)^2 * v.arcD (t+tick) (t-tick)^2]
  trop [p.kin_gap b,p.1.with_price b]

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
