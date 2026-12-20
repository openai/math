/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Staple
public import OAI.NumberTheory.RankCircuits.Dynamo.AlmostPrinciple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

abbrev On := Zoom.final.On
abbrev prev := Zoom.final.prev
abbrev nextSite := Zoom.final.next
abbrev tip := Zoom.final.terminal
abbrev tag := Zoom.final.tag 0

@[legal] theorem legal_tag : Legal tag := by unfold tag; legal
theorem on_tip : On tip := Zoom.final_good.terminal_on

def wa (v : Site) := ρ (Zoom.final.dist 0 v).a
def wb (v : Site) := ρ (Zoom.final.dist 0 v).b

theorem split_wire {v} (t : On v) (f : Pin → 𝕜) :
    (Zoom.final.dist 0 v).E f = wa v * f .a + wb v * f .b := by
  simp [Weights.E,wa,wb,(Zoom.final_good.no_feed t).1]

theorem weights {v} (t : On v) : 0 ≤ wa v ∧ 0 ≤ wb v ∧ wa v + wb v = 1 := by
  have h := (Zoom.final.dist 0 v).res_spec topS
  rw [(Zoom.final_good.no_feed t).1] at h
  unfold wa wb
  simpa using h

theorem barrier {s : 𝕜} (m : ρ W ≼ₐ[s] 1)
    (f : Site → 𝕜) (l : Legal f)
    (base : ∀ v, ¬On v → f v ≤ₐ[s] 0)
    (step : ∀ v, On v → f v ≤ₐ[s] wa v * f (prev v) + wb v * f (nextSite v))
    (v) : f v ≤ₐ[s] 0 :=
  Zoom.final_good.aprinciple damp_zero m f l 0 base
    (fun v t => by rw [split_wire t]; exact step v t) v


theorem harmonic {s : 𝕜} (m : ρ W ≼ₐ[s] 1)
    (f : Site → 𝕜) (l : Legal f)
    (base : ∀ v, ¬On v → f v = 0)
    (step : ∀ v, On v → f v =ₐ[s] wa v * f (prev v) + wb v * f (nextSite v))
    (v) : f v =ₐ[s] 0 := by
  have a := barrier m f l (fun v t => by trop [base v t]) (fun v t => by trop [step v t]) v
  have b := barrier m (fun v => -f v) (by legal)
    (fun v t => by trop [base v t])
    (by intro v t; rw [mul_neg,mul_neg]; trop [step v t]) v
  trop

/-- Label for the inlet. -/
def rear : Solo := .mk 0 inlet

end OAI.NumberTheory.RankCircuits.Dynamo.RP

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


/-- Final sequential run. -/
def route := D.run Zoom.final 0

def charge (f : Fuel) (v : Site) := D.cost (tag f v)

@[legal] theorem legal_route : Legal D.route := by unfold route; legal
omit [A.BoxCompact] in
@[legal] theorem legal_charge : Legal D.charge := by unfold charge; legal

variable (f : Fuel) (X : V.Pt) {v : Site}

theorem route_off (k : ¬On v) : D.route f X v = X :=
  D.run_off 0 f X k

theorem route_tip : D.route f X tip = D.stage f X := rfl

theorem cut (t : On v) :
    Cut (D.charge f v) (wa v) (wb v)
      (D.route f X (prev v)) (D.route f X v) (D.route f X (nextSite v)) := by
  refine ⟨(weights t).1,(weights t).2.1,?_⟩
  intro Y
  have e := (D.cost (Zoom.final.tag 0 f v)).gap
    (Zoom.final.dist 0 v)
    (fun i => D.run Zoom.final 0 f X (Zoom.final.wire v i)) Y
  rw [← D.run_on f X Zoom.final_good damp_zero t] at e
  simp only [fid,split_wire t,Template.wire,triple] at e
  unfold charge tag prev nextSite work route
  rw [Pt.d_comm Y (D.run _ _ _ _ v)]
  cash [(weights t).2.2]

theorem single_label (r : Row) {t} (b : |t| ≤ horizon) (v) :
    D.single r (.mk t v) X = D.route (.one r t) X v :=
  D.single_mk _ _ b v

theorem single_rear (r) : D.single r rear X = X := by
  rw [rear,D.single_label X r (by trop),D.route_off _ _ Zoom.final.inlet_off]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
