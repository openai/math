/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Benchmark

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def spark (t : ℝˢ) := v.D.spark (.one v.row t) v.X

@[legal] theorem legal_spark : Legal v.spark := by unfold spark; legal

theorem spark_motion {t u} (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap)
    (d : |t-u| ≤ 4*T) :
    |(v.spark t).d (v.spark u) - ρ (|t-u|)| ≤ ρ (|t-u|/U^50 + U^840) := by
  have s := (Fuel.swing_one v.row t u).mpr
    ⟨(Fuel.ok_one ..).mpr ht,(Fuel.ok_one ..).mpr hu,d⟩
  simpa only [spark,Fuel.sigma_one] using v.physics.motion v.trail (by simp [v.fresh]) s

theorem fired_spark {t} (b : |t| ≤ clockCap) :
    v.D.Fired (.all v.p.retire) v.S (.burn (.one v.row t) 1) (v.spark t) :=
  (v.trail.mono (v.p.le_all le_rfl)).fired_spark (by simp [b,burnOK_one])

theorem spark_force {t u} (b : |t| ≤ clockCap) (c : |u| ≤ clockCap) (d : t+block ≤ u) :
    v.force u (v.spark t) ≺ₐ[ρ W] 1 := by
  have h := v.fired_spark b
  have fresh : v.p.Fresh (.one v.row t) := by simp [v.fresh]
  have m := (Fuel.ok_one v.row t).mpr b
  have x := v.physics.lower v.trail fresh h
  have y := v.physics.upper v.trail fresh m

  rw [← spark,v.D.fire_apply] at y
  have g : v.D.rate (.one v.row t) (v.spark t) ≤ 2*ρ (3*W^5) := by xtrop
  have k := Cooler.one (r:=v.row) d
  have f := k.rate v.D (by trop) ((Fuel.ok_one ..).mpr c) (v.spark t)
    (fun _ _ b => v.physics.timed h (by simpa using b))
  rw [force,v.D.cost_burn_apply _ (show BurnOK spring by unfold BurnOK; trop),
    v.D.fire_apply, ← k.pen v.D,v.physics.pen0 h,add_zero]
  rtrop only [g,f,cold_tiny (show U ≤ block by trop)]

end Voice

theorem short_seed : Short seed := ⟨_,seed_ready,by xrtrop +cash⟩

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

theorem knot_seed (t) : v.knot seed t = v.spark (t-2*block) := by
  unfold knot seed spark
  rw [v.D.out_shift _ _ (Template.leaf_ok (by trop)) short_seed.good,
      Fuel.shift_one,v.D.out_leaf,neg_mul,← sub_eq_add_neg]

theorem seed_step {t u} (ht : |t| ≤ clockCap/2) (d : |t-u| ≤ block) :
    (v.knot seed t).d (v.knot seed u) ≤ ρ block + ρ (U^842) := by
  have k := v.spark_motion (show |t-2*block| ≤ clockCap by trop)
    (show |u-2*block| ≤ clockCap by trop)
    (by rw [sub_sub_sub_cancel_right]; trop)
  rw [sub_sub_sub_cancel_right] at k
  rw [knot_seed,knot_seed]
  rtrop

theorem spark_to_seed {t} (ht : |t| ≤ clockCap/2) :
    (v.spark t).d (v.knot seed t) ≤ 3 * ρ block := by
  have q : |t-(t-2*block)| = 2*block := by xtrop
  have k := v.spark_motion (show |t| ≤ clockCap by trop)
    (show |t-2*block| ≤ clockCap by trop) (by trop)
  rw [q] at k
  rw [knot_seed]
  xrtrop

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
