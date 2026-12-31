module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Sensor
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Return
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Station
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Ready.Fuel

/-!
# The measurements and channels

Common setup for discharging an ignition signal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I}

/-- A configuration after ignition and sending. -/
structure Bench (k : Knobs) (E : Engine F P) (q : I → Nat.Primes) where
  b : Plate
  D : (F.slot (b.X K .high)).Cut P.core
  L : Plate
  h : Ready k E q
  sp : Spark k E b D L
  sent : Sent k E q D L

namespace Bench

variable {E : Engine F P} {k : Knobs} {q : I → Nat.Primes}
  (j : Bench k E q)

abbrev A := j.b.X K .high
abbrev X := j.L.X K .high
abbrev band (i : I) := station k j.L (q i)
abbrev Y (i : I) := (j.band i).X K .high
abbrev meter (i : I) := (F.lens (shot (q i)) j.X (j.Y i)).screen
abbrev left (i : I) : Beam (F.slot j.X) (j.meter i) := F.left ..
abbrev right (i : I) : Beam (F.slot (j.Y i)) (j.meter i) := F.right ..

/-- Station measurements. -/
def probe (i : I) : (j.meter i).Flag P.full :=
  (j.right i).flag (sensor k F P (j.band i) .high i)

/-- The measurements replaced by passive versions plus a ramp. -/
def dry (i : I) : (j.meter i).Flag P.full :=
  (j.meter i).play (S.run P.dryPort (trim k.r (P.z i))) +
    ramp k.r ((j.right i).flag (F.age (j.Y i)))

/-- Target at payload. -/
def target : (F.slot j.X).Flag P.full :=
  (F.slot j.X).run P.corePort (j.L.display F .high P.x)

/-- Multiplier on response. -/
def gain := k.ℓ / j.A.mass

/-- First channel: scaled response. -/
def echo : (F.slot j.X).Flag P.full :=
  (E.full j.D j.X).scale j.gain

/-- Second channel: wound keeper. -/
def keep : (F.slot j.X).Flag P.full :=
  (F.slot j.X).run P.corePort (j.L.wind F .high 1 P.k)

/-- Third channel: clear keeper. -/
def keep' : (F.slot j.X).Flag P.full :=
  (F.slot j.X).run P.corePort ((F.slot j.X).play P.k')

def raw : (F.slot j.X).Flag P.full := j.echo + (j.keep + j.keep')

/-- The actual sum used is with trimmed keepers. -/
def result : (F.slot j.X).Flag P.full :=
  j.echo + (trim k.R j.keep + trim k.R j.keep')

abbrev Quote : (F.slot j.X).Flag P.full → ℝ → Prop :=
  Discharge.Quote (E.degree j.X) j.left k.rate j.target j.probe

theorem mass : 0 < j.A.mass := (half_pos j.h.alpha).trans_le j.sp.mass

theorem gain_pos : 0 < j.gain := div_pos j.h.l j.mass

theorem gain_le : j.gain ≤ k.scale :=
  div_le_div_of_nonneg_left j.h.l.le (half_pos j.h.alpha) j.sp.mass

theorem gain_mass : j.gain * j.A.mass = k.ℓ := div_mul_cancel₀ _ j.mass.ne'

theorem on (i) : (shot (q i)).On j.X (j.Y i) := j.h.star_on j.sp.cell i

theorem off (i) : Off j.A (j.Y i) :=
  (j.h.low j.sp.cell i).off j.h.toTune j.h.sky j.sp.high

theorem regular : j.X.Regular := j.h.sky.regular _ _

theorem short : j.X.Short := j.sp.cell.short

theorem energy : j.X.energy ≤ k.energy := j.sp.cell.energy j.h.toTune j.h.sky

theorem area (i) : k.area ≤ (shot (q i)).area j.X (j.Y i) :=
  j.h.area_le j.sp.cell i

theorem left_rk {B} (i) (x : (F.slot j.X).Cut B) :
    rk ((j.left i).cut x) = rk x := j.h.exact_left j.sp.cell i x

theorem right_rk {B} (i) (y : (F.slot (j.Y i)).Cut B) :
    rk ((j.right i).cut y) = rk y := j.h.exact_right j.sp.cell i y

theorem flame [Fintype K.G] : E.Flame j.D j.X :=
  j.h.law.flame (j.h.drive j.sp.high j.sp.fuse)
    (j.sp.cell.off j.h.sky j.sp.apart)

theorem allowance : E.allowance j.D j.X ≤ ↑k.allowance := by
  have a : j.A.mass ≤ k.s := j.sp.high.mass j.h.toTune
  have x : j.X.mass ≤ k.s := j.sp.cell.mass j.h.toTune
  have n : 0 ≤ j.A.mass + j.X.mass := add_nonneg j.mass.le j.X.mass_nonneg
  rw [Knobs.allowance, EReal.coe_add, EReal.coe_add, Engine.allowance]
  refine add_le_add (add_le_add (EReal.coe_le_coe
    (mul_le_mul a j.energy j.X.energy_nonneg j.h.s.le)) ?_) (EReal.coe_le_coe ?_)
  · apply (mul_le_mul_of_nonneg_left j.sp.cheap (EReal.coe_nonneg.mpr n)).trans
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe (mul_le_mul_of_nonneg_right (add_le_add a x) j.h.budget.le)
  · exact mul_le_mul (mul_le_mul a (add_le_add a x) n j.h.s.le)
      (j.sp.cell.μ j.h.toTune) (Side.mass_nonneg .low j.X.thick)
      (by positivity [j.h.s])

end Bench

theorem Tune.rpos {k : Knobs} (h : Tune k) : 0 < k.R := by linarith only [h.cap]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
