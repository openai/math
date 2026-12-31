module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BankTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Toll
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Scope and expenses in agency pricing

We use an entry cost proportional to quantity
`quota m L`; a relative saving `tiny` within the effective work
registers (probes of moderate size) and `minor` globally through
heating. The former is the punchier estimate, enabling carving the
heated samples with room at the edges.

Potentials `L` add and thus quotas multiply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real

variable {m : Micro} {B : ℝ}

/-- Lengths throughout in local width units; prices mostly of order u.
(Width may exceed the normal counter limit slightly for an extension
argument.) -/
structure Arcade (m : Micro) (B : ℝ) where
  u : ℝ
  H : ℝ
  fast : BrashM m
  cash : Brash m B
  pos : 0 < u
  lower : u/B ≤ H
  upper : H ≤ u * B^20

/-- Reference quantity for a register. -/
def quota (m : Micro) (L : ℝ) := exp (-workerClock m * L)

lemma quota_pos (m : Micro) (L : ℝ) : 0 < quota m L := exp_pos _
positivity_by quota _ _ using quota_pos

lemma quota_add (m : Micro) (x y : ℝ) :
    quota m (x+y) = quota m x * quota m y := by
  simp [quota,mul_add,exp_add]

lemma quota_anti (m : Micro) : Antitone (quota m) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by simp; positivity))

namespace Arcade

variable (a : Arcade m B)

positivity_by u _ using pos

lemma Hpos : 0 < a.H := (div_pos a.pos a.cash.pos).trans_le a.lower

positivity_by H _ using Hpos

-- numeral helper
include a in
lemma riches : 1000000000 ≤ B := a.cash.lo

lemma scope : 1000000000 ≤ B ∧ 0 < a.u ∧ a.u/B ≤ a.H ∧ a.H ≤ a.u * B^20 :=
  ⟨a.riches,a.pos,a.lower,a.upper⟩

include a in
lemma data :
    Big m.M ∧ 1000000000 ≤ B ∧ B ≤ m.M^(0.000001 : ℝ) ∧
    m.M ^ (1.99 : ℝ) ≤ workerClock m ∧ workerClock m ≤ m.M ^ 2 :=
  ⟨a.fast.1,a.riches,a.cash.hi a.fast,
    by growth unfold [workerClock,Micro.workerAmp] [a.fast],
    by growth unfold [workerClock,Micro.workerAmp] [a.fast]⟩

/-- Standard price tolerance. -/
def tick : ℝ := a.u/B^6

lemma tick_pos : 0 < a.tick := div_pos a.pos (pow_pos a.cash.pos _)

positivity_by tick _ using tick_pos

/-- Probe-radius range for typical tilt expenses. Radius is measured
in units multiplying u, after scaling distances up by √r. -/
def Range (_ : Arcade m B) (R : ℝ) :=
  B^10 ≤ R ∧ R ≤ m.M ^ (0.2 : ℝ)

/-- Relative allowance. -/
def tip (_ : Arcade m B) (R : ℝ) := exp (-workerClock m / R^4)

lemma tip_pos (R : ℝ) : 0 < a.tip R := exp_pos _
positivity_by tip _ _ using tip_pos

abbrev tiny := a.tip (B^10)
abbrev minor := a.tip (m.M ^ (0.2 : ℝ))

lemma streets : a.Range (B^10) :=
  ⟨le_rfl, by growth [a.data]⟩

lemma suburbs : a.Range (m.M ^ (0.2 : ℝ)) :=
  ⟨a.streets.2, le_rfl⟩

def tilt (R : ℝ) := workerClock m / a.u / R^3

lemma tilt_pos {R} (hR : a.Range R) : 0 < a.tilt R :=
  div_pos (by positivity) (pow_pos ((pow_pos a.cash.pos _).trans_le hR.1) _)

lemma tilt_min {R} (hR : a.Range R) : 1 ≤ a.u * a.tilt R := by
  growth unfold [tilt] [a.data,a.pos,hR.1,hR.2]

lemma bill {R L d : ℝ} (hR : a.Range R)
    (hd : 0 ≤ d) (short : √(workerClock m) * d ≤ a.u * R) :
    toll (-workerClock m * L) a.tick d (a.tilt R) ≤ a.tip R * quota m L := by
  growth unfold [toll,tilt,tick,tip,quota] [a.data,a.pos,hR.1,hR.2,hd,short]

lemma bill_div {R L d : ℝ} (hR : a.Range R)
    (hd : 0 ≤ d) (short : √(workerClock m) * d ≤ a.u * R) :
    toll (-workerClock m * L) a.tick d (a.tilt R) / (a.tilt R) ≤
      a.u * a.tip R * quota m L := by
  rw [div_le_iff₀ (a.tilt_pos hR)]
  refine (a.bill hR hd short).trans ?_
  linear_combination a.tip R * quota m L * a.tilt_min hR

/-- Absorb a loosening of the rectangle. -/
lemma widen {L L' : ℝ} (h : L - 1/B^300 ≤ L') :
    a.tiny * quota m L' ≤ a.minor * quota m L := by
  refine (mul_le_mul_of_nonneg_left (quota_anti _ h) (by positivity)).trans ?_
  rw [sub_eq_add_neg,add_comm L,quota_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  growth unfold [tiny,minor,tip,quota] [a.data]

lemma tiny_le_minor : a.tiny ≤ a.minor := by
  growth unfold [tiny,minor,tip] [a.data]

lemma minor_small : a.minor ≤ exp (-(m.M^ (1.1 : ℝ))) := by
  growth unfold [minor,tip] [a.data]

end Arcade

/-- Width boost per bank. -/
def extra (B : ℝ) : ℝ := 1/B^400

lemma Arcade.extra_pos (a : Arcade m B) : 0 < extra B :=
  one_div_pos.mpr (pow_pos a.cash.pos _)

lemma Arcade.extra_le (a : Arcade m B) : extra B ≤ 1/B^10 := by
  growth unfold [extra] [a.riches]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
