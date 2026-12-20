/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Cool

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

structure Physics (S : V.Pt) : Prop extends D.Launch S where
  pen0 {p f c X} : D.Fired p S (.burn f c) X → D.penalty f X = 0
  timed {p d r t Y} : D.Fired p S d Y → d.Has r t → D.Timed r t Y
  mutuality (d e w X) :
    D.cost d ((D.cost e).prox w X) ≤ w.E (fun i => D.cost d (X i))

/-- Ready to run warm fresh fuel. -/
structure Ready (S : V.Pt) (f : Fuel) (X : V.Pt) : Prop where
  physics : D.Physics S
  passive : ∃ p : Permit, D.Trail p S X ∧ p.Fresh f
  warm : Warm f

structure Session (S : V.Pt) (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt) : Prop
    extends D.Ready S f X where
  good : e.Good
  damp : Damp r

variable (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt)

/-- Charged amount per unit conductance. -/
def toll (v : Site) : 𝕜 := D.cost (e.tag r f v) (D.run e r f X v)

/-- Anchor for executions at all clocks. -/
def ice : V.Pt := D.spark (deep f) X

@[legal] theorem legal_toll : Legal (@toll A _ E V) := by unfold toll; legal

@[legal] theorem legal_ice : Legal (@ice A _ E V) := by unfold ice; legal

@[trop_trigger toll, cash_rule rhs]
theorem toll_nonneg (v) : 0 ≤ D.toll e r f X v := Loss.nonneg ..

variable {D e r f X} {S : V.Pt}

theorem Ready.session (h : D.Ready S f X) (g : e.Good) (d : Damp r) :
    D.Session S e r f X := ⟨h,g,d⟩

namespace Session

variable (h : D.Session S e r f X) {v : Site}
include h

theorem seq : D.Session S e 0 f X := h.toReady.session h.good damp_zero

theorem fuel_ok (t : e.On v) : (e.fuel f v).OK := h.good.fuel_ok t h.warm

theorem charged (t : e.On v) :
    ∃ p, D.Charged p S (e.tag r f v) (e.dist r v)
      (fun i => D.run e r f X (e.wire v i)) (D.run e r f X v) := by
  obtain ⟨p,x,_⟩ := h.passive
  exact ⟨_, (x.mono (p.le_all le_rfl)).charged_run h.good h.damp h.warm (by simp) t⟩

theorem burn (t : e.On v) (m : e.mode v ≠ .mix) :
    ∃ p, D.Fired p S (.burn (e.fuel f v) (e.scale r v)) (D.run e r f X v) := by
  obtain ⟨p,c⟩ := h.charged t
  rw [Template.tag,ite_eq_right m] at c
  exact ⟨p,c.fired⟩

theorem gap (t : e.On v) (Y) :
    D.toll e r f X v +
        fid (e.dist r v) (fun i => D.run e r f X (e.wire v i)) (D.run e r f X v)
        + (D.run e r f X v).d Y ^ 2/2 ≤
      D.cost (e.tag r f v) Y +
        fid (e.dist r v) (fun i => D.run e r f X (e.wire v i)) Y :=
  (h.charged t).choose_spec.gap Y

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
