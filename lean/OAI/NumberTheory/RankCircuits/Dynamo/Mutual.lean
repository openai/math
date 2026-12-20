module
public import OAI.NumberTheory.RankCircuits.Dynamo.Session

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

variable {D} {S : V.Pt}

namespace Physics
variable (h : D.Physics S)
include h

theorem run_cost (k : Tag) {e r} (f : Fuel) (X : V.Pt) (v)
    (ok : Template.Good e) (d : Damp r) :
    D.cost k (D.run e r f X v) ≤ D.cost k X := by
  apply ok.principle d (fun v => D.cost k (D.run e r f X v)) (by legal)
  · intro v t
    rw [D.run_off r f X t]
  intro v t
  rw [D.run_on f X ok d t]
  exact h.mutuality ..

theorem single_cost (k r i X) : D.cost k (D.single r i X) ≤ D.cost k X :=
  h.run_cost _ _ _ _ Zoom.final_good damp_zero

theorem advance_cost (k i c X) : D.cost k (D.advance i c X) ≤ D.cost k X := by
  unfold advance
  split
  · unfold pulse
    apply (h.mutuality ..).trans
    rw [Weights.E_const]
    exact h.run_cost _ _ _ _ Zoom.final_good damp_zero
  unfold duoseg
  have a : 0 ≤ ρ c.duo.ratio := by rtrop
  have b : ρ c.duo.ratio ≤ 1 := by rtrop
  apply ((D.cost k).convex _ _ a b).trans
  cash [h.single_cost k c.row c.duo.a X,h.single_cost k c.row c.duo.b X]

end Physics
end OAI.NumberTheory.RankCircuits.Harp.Instrument
