/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Hearth.Score
public import OAI.NumberTheory.RankCircuits.Harp.Clock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Harp Growth ScaleSeq Hearth Arena
set_option synthInstance.maxSize 4096

section band
variable {G : Scale} {A : Arena G} {E : EC.Env} {V : A.Obj}
variable (D : Instrument E V) {b} (a : Audible G b)

theorem band_total (f : Fuel) (g) :
    D.band a (f.total g) = f.total (fun r t => D.band a (g r t)) := by
  cases f using Fuel.cases <;> simp [band_add]

theorem band_total_apply (f : Fuel) (g) (X) :
    D.band a (f.total g) X = f.total (fun r t => D.band a (g r t) X) := by
  cases f using Fuel.cases <;> simp [band_add,Loss.add_apply]

end band

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable (D : Instrument E V)

/-- Ignition charge (aggregate over the one or two rows). -/
def fire (f : Fuel) := D.dense (f.fire E)

/-- `j` charge (aggregate over the one or two rows). -/
def rate (f : Fuel) := D.dense (f.total (j E))

/-- Tilt penalty over `f`. -/
def penalty (f : Fuel) := D.dense (f.total (fun r _ => pen E r))

/-- Charge. -/
def cost (d : Tag) := D.dense (d.score E)

@[legal] theorem legal_fire : Legal (@fire A E V) := by unfold fire dense; legal
@[legal] theorem legal_rate : Legal (@rate A E V) := by unfold rate Fuel.total dense; legal
@[legal] theorem legal_penalty : Legal (@penalty A E V) := by unfold penalty Fuel.total dense; legal
@[legal] theorem legal_cost : Legal (@cost A E V) := by unfold cost dense; legal

variable (r : Row) (t : ℝˢ) (s : Row) (u : ℝˢ)
theorem fire_one :
    D.fire (.one r t) = D.dense (ign E r t) := by
  simp [fire,Fuel.fire,dense]
theorem fire_pair :
    D.fire (.pair r t s u) = D.dense (ign E r t) + D.dense (ign E s u) := by
  simp [fire,Fuel.fire,dense, band_add]
theorem rate_one :
    D.rate (.one r t) = D.dense (j E r t) := by
  simp [rate,dense]
theorem rate_pair :
    D.rate (.pair r t s u) = D.dense (j E r t) + D.dense (j E s u) := by
  simp [rate,dense, band_add]
theorem penalty_one :
    D.penalty (.one r t) = D.dense (pen E r) := by
  simp [penalty,dense]
theorem penalty_pair :
    D.penalty (.pair r t s u) = D.dense (pen E r) + D.dense (pen E s) := by
  simp [penalty,dense, band_add]

theorem fire_apply (f : Fuel) (X) : D.fire f X = D.rate f X + D.penalty f X := by
  cases f using Fuel.cases <;> simp [fire_one,fire_pair,rate_one,rate_pair,penalty_one,penalty_pair,ign,dense,band_add,Loss.add_apply]
  ring

theorem rate_apply (f : Fuel) (X) :
    D.rate f X = f.total (fun i a => D.dense (j E i a) X) :=
  D.band_total_apply ..

@[simp] theorem penalty_shift (f : Fuel) (a) :
    D.penalty (f.shift a) = D.penalty f := by cases f using Fuel.cases <;> simp [penalty_one,penalty_pair]

@[simp] theorem cost_idle : D.cost .idle = 0 := by simp [cost,dense,Tag.score_idle]

theorem cost_burn (f) {c} (h : BurnOK c) :
    D.cost (.burn f c) = topS.res c • D.fire f := by
  rw [cost,Tag.score_burn_of_ok _ _ h]; exact D.band_scale ..

theorem cost_burn_apply (f) {c} (h : BurnOK c) (X) :
    D.cost (.burn f c) X = topS.res c * D.fire f X := by
  rw [D.cost_burn _ h,Loss.smul_apply,max_eq_left h.pos.le]

@[simp] theorem cost_burn_one (f) : D.cost (.burn f 1) = D.fire f := by
  ext; rw [D.cost_burn_apply _ burnOK_one,Scale.res_one,one_mul]

theorem cost_pulse (i) :
    D.cost (.pulse r t i) = topS.res pulseTime • D.dense (flash E r t i) := by
  rw [cost,Tag.score_pulse]; exact D.band_scale ..

end OAI.NumberTheory.RankCircuits.Harp.Instrument
