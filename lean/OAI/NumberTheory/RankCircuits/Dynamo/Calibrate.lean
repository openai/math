module
public import OAI.NumberTheory.RankCircuits.Dynamo.Acceleration
public import OAI.NumberTheory.RankCircuits.Polygon.Path

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


def gridline (i : ℕˢ) := v.curve (i*tick)

@[legal] theorem legal_gridline : Legal v.gridline := by unfold gridline; legal

namespace Attentive

variable {v} (p : v.Attentive)
include p

private theorem line_bend {i : ℕˢ} (b : i*tick ≤ T) :
    Polygon.defect (v.gridline i) (v.gridline (i+1)) (v.gridline (i+1+1)) ≤ v.bend^2 := by
  have w := p.acceleration (t:=(i+1 : ℕˢ)*tick) (by xrtrop +cash)
  rw [show (i+1:ℕˢ)*tick-tick=i*tick from by xrtrop +cash,
    show (i+1:ℕˢ)*tick+tick=(i+1+1:ℕˢ)*tick from by xrtrop +cash] at w
  exact w


theorem grid_est (n : ℕˢ) (b : n*tick ≤ T) :
    |v.arcD 0 (n*tick)^2 - (ρ (n*tick))^2 * v.pace| ≤
      (ρ n)^2 * (τ^2 + 6*(ρ n)^2*v.bend^2) := by
  have m : topS.Mod n := by trop
  have q (i) (hi : i < n) :
      (v.gridline i).d (v.gridline (i+1)) ^ 2 =ₐ[uR] hR^2 * v.pace :=
    p.1.step_sq (by xrtrop +cash) (by xrtrop +cash) (by xrtrop +cash)
  have lo := Polygon.chord_sq_lower v.gridline (by legal) n m
    (show 0 ≤ v.bend by trop) (fun i h => p.line_bend (by xrtrop +cash))
    (hR^2*v.pace-τ^2) (fun i h => by trop [q i h])
  have up := Polygon.chord_sq_upper v.gridline (by legal) n m
    (hR^2*v.pace+τ^2) (fun i h => by trop [q i h])
  have g : (v.gridline 0).d (v.gridline n) = v.arcD 0 (n*tick) := by
    unfold gridline arcD
    rw [show (0:ℕˢ)*tick=0 from by xrtrop +cash]
  rw [g] at lo up
  rw [Scale.res_mul m (by trop), ← hR]
  cash only [lo,up]


omit p in
private theorem yardstick (v : Voice E V) {s} (l : U^911 ≤ s) (b : s ≤ T) :
    v.arcD 0 s - ρ s ≺ ρ s := by
  unfold arcD
  have a := v.spark_motion (t:=0) (u:=s) (by trop) (by trop) (by trop)
  rw [show |0-s| = s from by trop] at a
  rtrop [Pt.abs_d_sub_pair (v.curve 0) (v.spark 0) (v.curve s) (v.spark s),
    v.track (t:=0) (by trop),v.track (t:=s) (by trop)]

theorem pace : v.pace =ₐ[2] 1 := by
  let n := powerN 0 21398
  have b : n*tick ≤ T := by unfold n; trop
  have lo : U^911 ≤ n*tick := by unfold n; trop
  have up : n*tick ≤ U^919 := by unfold n; trop
  have u : 0 < ρ (n*tick) ∧ ρ (n*tick) = ρ n*hR ∧ ρ (n*tick) ≼ uR^919 := by
    refine ⟨by rtrop, Scale.res_mul (by trop) (by trop), ?_⟩
    xrtrop unfold [uR]
  have m : v.arcD 0 (n*tick)^2 - (ρ (n*tick))^2 * v.pace
      ≺ (ρ (n*tick))^2 * (1+v.pace) := by
    trop only [u,p.grid_est n b]
  xtrop only [u.1,m,yardstick v lo b]


theorem calibrated {t} (b : Midwatch t) : v.a t =ₐ[2] 1 := by
  trop [p.pace,p.1.with_price b]

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
