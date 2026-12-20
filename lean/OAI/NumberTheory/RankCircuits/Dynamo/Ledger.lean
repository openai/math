/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Session

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Baseline rebate on squared distances to the boundary. -/
def rebate (f : Fuel) (E : EC.Env) := 2 * (f.base E - ρ (3*W^5))

@[legal] theorem legal_rebate (E : EC.Env) : Legal (fun f => rebate f E) := by
  unfold rebate; legal

namespace Template

open Classical in
/-- Rebate, paid only for off vertices. -/
def refund (e : Template) (f : Fuel) (E : EC.Env) (u : Site) :=
  if e.On u then (0:𝕜) else rebate f E

@[legal] theorem legal_refund (E : EC.Env) : Legal (fun e f u => refund e f E u) := by
  unfold refund; legal

theorem Good.wire_on {e : Template} (h : e.Good) {v} (t : e.On v) (m : e.mode v ≠ .ignite) :
    ∀ i, e.On (e.wire v i)
  | .a => (h.arcs t m).1
  | .b => (h.arcs t m).2
  | .c => h.back t

end Template
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

def debit (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt) (v : Site) :=
  (D.run e r f X v).d (D.ice f X) ^ 2 - e.refund f E v


/-- Reimbursed d² of a wire. -/
def spanCost (e : Template) (r : ℝˢ) (f : Fuel) (X : V.Pt) (v : Site) (i : Pin) :=
  (D.run e r f X v).d (D.run e r f X (e.wire v i)) ^ 2 - e.refund f E (e.wire v i)

@[legal] theorem legal_debit : Legal (@debit A _ E V) := by unfold debit; legal

@[legal] theorem legal_spanCost : Legal (@spanCost A _ E V) := by unfold spanCost; legal

namespace Session
variable {D} {S X : V.Pt} {e : Template} {r : ℝˢ} {f : Fuel} {v : Site}
variable (h : D.Session S e r f X)
include h

private theorem ice_data :
    0 ≤ X.d (D.ice f X) ^ 2 - rebate f E ∧
    X.d (D.ice f X) ^ 2 - rebate f E ≤ ρ (W^6) ∧
    D.penalty (deep f) (D.ice f X) = 0 ∧
    D.rate (deep f) (D.ice f X) ≤ ρ (W^6) := by
  obtain ⟨p,x,a⟩ := h.passive
  have b := deep_ok h.warm.1
  have c := (x.mono (p.le_all le_rfl)).fired_spark (f:=deep f)
    (by simp [b,burnOK_one])
  rw [← deep_fresh] at a
  have lo := h.physics.lower x a c
  have hi := h.physics.upper x a b
  rw [deep_base] at lo hi
  rw [D.fire_apply] at hi
  have pen := h.physics.pen0 c
  rw [X.d_comm]
  unfold ice rebate
  xrtrop


private theorem test (t : e.On v) :
    2 * D.cost (e.tag r f v) (D.ice f X) ≤ ρ (1/W^110) := by
  have z : Cooler W (deep f) (e.fuel f v) := deep_cooler h.warm (h.good.offset t)
  obtain ⟨p,x,_⟩ := h.passive
  have c := (x.mono (p.le_all le_rfl)).fired_spark (f:=deep f)
    (by simp [deep_ok h.warm.1,burnOK_one])
  have m := z.rate D (by trop) (h.fuel_ok t) (D.ice f X)
    (fun _ _ b => h.physics.timed c (by simpa))
  rw [h.good.cost D h.damp t,D.fire_apply,← z.pen D,h.ice_data.2.2.1,add_zero]
  rtrop [h.ice_data.2.2.2, e.scale_bounds r v, cold_tiny (show U ≤ W by trop)]

theorem debit_off (k : ¬e.On v) :
    0 ≤ D.debit e r f X v ∧ D.debit e r f X v ≤ ρ (W^6) := by
  rw [debit,Template.refund,ite_eq_right k,D.run_off r f X k]
  exact ⟨h.ice_data.1,h.ice_data.2.1⟩

theorem debit_nonneg (v) : 0 ≤ D.debit e r f X v := by
  by_cases t : e.On v
  · simpa [debit,Template.refund,t] using sq_nonneg ((D.run e r f X v).d (D.ice f X))
  exact (h.debit_off t).1


theorem span_nonneg (t : e.On v) (i : Pin) : 0 ≤ D.spanCost e r f X v i := by
  unfold spanCost Template.refund; split
  · cash
  rename_i n
  rw [D.run_off r f X n]
  have k : e.mode v = .ignite := by
    by_contra m
    exact n (h.good.wire_on t m i)
  obtain ⟨_,c⟩ := h.burn t (by rw [k]; standardize; simp)
  obtain ⟨p,x,a⟩ := h.passive
  have b : p.Fresh (e.fuel f v) := by simpa [Template.fuel]
  have m := h.physics.lower x b c
  rw [Template.fuel,Fuel.base_shift] at m
  cash unfold [rebate]

theorem spans_nonneg (t : e.On v) :
    0 ≤ (e.dist r v).E (D.spanCost e r f X v) := by
  focus_sum; exact h.span_nonneg t

theorem debit_step (t : e.On v) :
    D.debit e r f X v + 2 * D.toll e r f X v + (e.dist r v).E (D.spanCost e r f X v) ≤
      (e.dist r v).E (fun i => D.debit e r f X (e.wire v i)) + ρ (1/W^110) := by
  have k := h.gap t (D.ice f X)
  unfold fid at k
  simp_rw [Pt.d_comm (D.ice f X)] at k
  unfold debit spanCost
  rw [show e.refund f E v = 0 by simp [Template.refund,t]]
  atom_sum
  cash [h.test t]


theorem debit_le (v) : D.debit e r f X v ≤ 2 * ρ (W^6) := by
  have k := h.good.principle_eps h.damp (D.debit e r f X) (by legal)
    (show 0 ≤ ρ (1/W^110) by rtrop) _ (fun _ t => (h.debit_off t).2)
    (fun _ t => by cash [h.debit_step t,h.spans_nonneg t]) v
  xrtrop

theorem charges (t : e.On v) :
    D.toll e r f X v + (e.dist r v).E (D.spanCost e r f X v) ≤ ρ (W^7) := by
  have k : (e.dist r v).E (fun i => D.debit e r f X (e.wire v i)) ≤ 2 * ρ (W^6) := by
    focus_sum; exact fun _ => h.debit_le _
  rtrop [h.debit_nonneg v,h.debit_step t]

theorem toll_le (t : e.On v) : D.toll e r f X v ≤ ρ (W^7) := by
  cash [h.charges t,h.spans_nonneg t]

theorem ice_d (t : e.On v) : (D.run e r f X v).d (D.ice f X) ≤ ρ (W^4) := by
  have k := h.debit_le v
  rw [debit,Template.refund,ite_eq_left t] at k
  rtrop

theorem root_d (v) : (D.run e r f X v).d X ≤ ρ (J^6) := by
  by_cases t : e.On v
  · have k := h.ice_data.2.1
    rw [X.d_comm,rebate] at k
    rtrop [h.ice_d t,(D.run e r f X v).d_triangle (D.ice f X) X]
  rw [D.run_off r f X t,Pt.d_self]
  rtrop

end Session
end OAI.NumberTheory.RankCircuits.Harp.Instrument
