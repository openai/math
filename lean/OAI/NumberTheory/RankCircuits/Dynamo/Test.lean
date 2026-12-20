module
public import OAI.NumberTheory.RankCircuits.Dynamo.Ledger
public import OAI.NumberTheory.RankCircuits.Dynamo.Deficit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Template

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Deficit for X at bill C, testing against point Y with offered charge b. -/
def need (e : Template) (r : ℝˢ) (X : Site → V.Pt) (C : Site → g.R)
    (v : Site) (Y : V.Pt) (b : g.R) :=
  deficit (e.dist r v) (fun i => X (e.wire v i)) (X v) Y (C v) b

@[legal] theorem legal_need : Legal (@need g A) := by unfold need; legal

theorem need_step (e : Template) (r : ℝˢ) (X Y : Site → V.Pt)
    (C F : Site → g.R) (v) :
    (X v).d (Y v) ^ 2 ≤
      (e.dist r v).E (fun i => (X (e.wire v i)).d (Y (e.wire v i)) ^ 2) +
      2 * (e.need r X C v (Y v) (F v) + e.need r Y F v (X v) (C v)) :=
  deficit_step ..

end Template
namespace Template.Good

variable {A : Arena topS} {V : A.Obj} {e : Template} {r : ℝˢ}

theorem compare (h : e.Good) (d : Damp r)
    (X Y : Site → V.Pt) (C F : Site → 𝕜) (lx : Legal X) (ly : Legal Y)
    (base : ∀ v, ¬e.On v → X v = Y v)
    {ε : 𝕜} (nn : 0 ≤ ε)
    (step : ∀ v, e.On v → 2 * (e.need r X C v (Y v) (F v) +
      e.need r Y F v (X v) (C v)) ≤ ε)
    (v) :
    (X v).d (Y v) ^ 2 ≤ ρ netCap * ε := by
  simpa using h.principle_eps d (fun v => (X v).d (Y v) ^ 2) (by legal) nn 0
    (by intro v k; simp [base v k])
    (fun v t => (e.need_step r X Y C F v).trans (add_le_add le_rfl (step v t))) v

end Template.Good
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

namespace Session
variable {D} {S X : V.Pt} {e : Template} {r : ℝˢ} {f : Fuel} {v : Site}
variable (h : D.Session S e r f X)
include h

theorem need (t : e.On v) (Y b) :
    e.need r (D.run e r f X) (D.toll e r f X) v Y b ≤ D.cost (e.tag r f v) Y - b := by
  cash [h.gap t Y] unfold [Template.need,deficit]

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
