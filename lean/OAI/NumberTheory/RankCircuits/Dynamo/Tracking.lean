module
public import OAI.NumberTheory.RankCircuits.Dynamo.Diagonal
public import OAI.NumberTheory.RankCircuits.Dynamo.Euler

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


open Zoom

private theorem exists_ignition :
    ∃ v, final.On v ∧ final.mode v = .ignite := by
  classical
  by_contra! h
  have z := final_good.principle damp_zero
    (fun v => if final.On v then (1:𝕜) else 0)
    (by legal) (C:=0) (fun v k => by rw [ite_eq_right k])
    (by
      intro v t
      simp only [ite_eq_left t]
      focus_sum; intro i
      rw [ite_eq_left (final_good.wire_on t (h v t) i)])
    final.terminal
  simp [final_good.terminal_on] at z; cash only [z]

private theorem route_ignition {v} (t : final.On v) (m : final.mode v = .ignite)
    (f : Fuel) (X : V.Pt) :
    D.route f X v = D.spark (f.shift (final.offset v)) X := by
  rw [route,D.run_on f X final_good damp_zero t, Template.tag,m,
    ite_eq_right (by standardize; simp), final_good.scale_zero t,
    Template.power_ignite m,Template.fuel,D.cost_burn_one, spark,
    ← Weights.uniform (final.dist 0 v)]
  obtain ⟨p,q⟩ := final_good.ignite t m
  apply Weights.pin_irrel _ _ (final_good.no_feed t).1 <;> simp [Template.wire,p,q]

namespace Plate

variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p

variable {t u : ℝˢ}

theorem track_one (b : |t| ≤ horizon) :
    (D.stage (.one r t) X).d (D.spark (.one r t) X) ≤ ρ (U^910) :=
  let ⟨_,a,h,_⟩ := p.passive
  Voice.track ⟨D,S,_,X,r,p.physics,a,h⟩ b

theorem track (b : |t| ≤ 12 * W^3) (c : |u| ≤ 12 * W^3) :
    (D.stage (.pair r t s u) X).d (D.spark (.pair r t s u) X) ≤ ρ (U^911) := by
  obtain ⟨v,k,m⟩ := exists_ignition
  have t0 : |t| ≤ horizon := by trop
  have u0 : |u| ≤ horizon := by trop
  have a := final_good.offset k
  have d := p.route_metric t0 u0
    (show |t-final.offset v| ≤ horizon by trop)
    (show |u-final.offset v| ≤ horizon by trop)
    tip v
  simp only [route_tip,D.route_ignition k m,Fuel.shift_pair,Fuel.shift_one,
    sub_add_cancel] at d
  xrtrop [p.track_one t0,p.symm.track_one u0] unfold [rQ]

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
