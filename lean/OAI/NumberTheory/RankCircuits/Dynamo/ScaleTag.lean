module
public import OAI.NumberTheory.RankCircuits.Dynamo.Principle
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[internal] def Band (c : ℝˢ) (f : Fuel) : Prop :=
  f.OK ∧ ∀ r t, f.Has r t → |t| ≤ c

/-- Allow ample margin around the standard center range. -/
@[internal] def Warm (f : Fuel) := Band (clockCap/2) f

theorem band_one (c r t) (le : c ≤ clockCap) :
    Band c (.one r t) ↔ |t| ≤ c := by simp [Band]; exact fun h => h.trans le
theorem band_pair (c r t s u) (le : c ≤ clockCap) :
    Band c (.pair r t s u) ↔ r ≠ s ∧ |t| ≤ c ∧ |u| ≤ c := by
  simp only [Band,Fuel.ok_pair,Fuel.has_pair,or_imp,forall_and,and_imp]
  constructor
  · rintro ⟨⟨ne,_,_⟩,x,y⟩; exact ⟨ne,x _ _ rfl rfl,y _ _ rfl rfl⟩
  rintro ⟨ne,x,y⟩
  refine ⟨⟨ne,x.trans le,y.trans le⟩,?_,?_⟩
  · rintro _ _ _ rfl; exact x
  rintro _ _ _ rfl; exact y
theorem Band.mono {a b f} (h : Band a f) (le : a ≤ b) : Band b f :=
  ⟨h.1,fun _ _ t => (h.2 _ _ t).trans le⟩

theorem Warm.shift_ok {f} (h : Warm f) {s} (hs : |s| ≤ offsetMax) :
    (f.shift s).OK := by
  cases f using Fuel.cases
  · rw [Warm,band_one _ _ _ (by trop)] at h
    simp; trop
  rw [Warm,band_pair _ _ _ _ _ (by trop)] at h
  obtain ⟨ne,x,y⟩ := h
  simp [ne]; trop

namespace Template
variable (e : Template)

open Classical in
@[internal] def power (v : Site) : ℝˢ :=
  if e.mode v = .mix then 0 else if e.mode v = .ignite then 1 else spring

@[internal] def scale (r : ℝˢ) (v : Site) : ℝˢ :=
  e.gain r v * e.power v

@[internal] def fuel (f : Fuel) (v : Site) : Fuel :=
  f.shift (e.offset v)

open Classical in
@[internal] def tag (r : ℝˢ) (f : Fuel) (v : Site) : Tag :=
  if e.mode v = .mix then .idle else .burn (e.fuel f v) (e.scale r v)

theorem power_bounds (v) : 0 ≤ e.power v ∧ e.power v ≤ 1 := by
  unfold power; split_ifs <;> trop

theorem scale_bounds (r v) : 0 ≤ e.scale r v ∧ e.scale r v ≤ 1 := by
  unfold scale gain
  obtain ⟨p,q⟩ := e.power_bounds v
  have n := (e.dist r v).spec
  constructor
  · trop
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (by trop) p q

variable {e} {v : Site}

theorem power_ignite (i : e.mode v = .ignite) : e.power v = 1 := by
  have : Mode.ignite ≠ .mix := by standardize; simp
  simp [power,i,this]

theorem power_lb (m : e.mode v ≠ .mix) : spring ≤ e.power v := by
  rw [power,ite_eq_right m]; split <;> trop

namespace Good
variable (h : e.Good) {r : ℝˢ}
include h

theorem scale_zero (t : e.On v) : e.scale 0 v = e.power v := by
  rw [scale,(h.no_feed t).2,one_mul]

theorem fuel_ok (t : e.On v) {f} (b : Warm f) : (e.fuel f v).OK :=
  b.shift_ok (h.offset t)

theorem scale_lb (d : Damp r) (t : e.On v) (m : e.mode v ≠ .mix) :
    1/W^42 ≤ e.scale r v := by
  unfold scale; trop [h.bounds t d,power_lb m]

theorem scale_ok (d : Damp r) (t : e.On v) (m : e.mode v ≠ .mix) :
    BurnOK (e.scale r v) := by
  unfold BurnOK; trop [h.scale_lb d t m,e.scale_bounds r v]

theorem allows (d : Damp r) (t : e.On v) {f} (b : Warm f) {p : Permit}
    (row : ∀ i, f.Uses i → i ∈ p.rows) :
    p.Allows (e.tag r f v) := by
  unfold tag; split
  · simp
  rename_i m
  rw [Permit.allows_burn]
  exact ⟨h.fuel_ok t b,h.scale_ok d t m,by simpa [fuel] using row⟩

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} (D : Instrument E V)

theorem cost (d : Damp r) (t : e.On v) (f) (X) :
    D.cost (e.tag r f v) X = ρ (e.scale r v) * D.fire (e.fuel f v) X := by
  unfold tag; split
  · rename_i m
    simp [scale,power,m]
  rename_i m
  exact D.cost_burn_apply _ (h.scale_ok d t m) _

theorem cost_split (d : Damp r) (t : e.On v) (f) (X) :
    D.cost (e.tag r f v) X = ρ (e.gain r v) * D.cost (e.tag 0 f v) X := by
  rw [h.cost D d t,h.cost D damp_zero t,h.scale_zero t,scale]
  rw [Scale.res_mul (show topS.Mod (e.gain r v) from by unfold gain; trop)
    (show topS.Mod (e.power v) by trop [e.power_bounds v]),mul_assoc]

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
