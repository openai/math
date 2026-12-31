module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ignite
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Prices against an approximate current at the probe duration
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}


open Real EN

variable {L : Lab K} {G : Geo K}

/-- Distances in price units. -/
def sweepD (m : Micro) {X : Type*} [Dist X] (x y : X) :=
  √(workerClock m) * dist x y

section
variable {X : Type*} [MetricSpace X]

lemma sweepD_nonneg (m : Micro) (x y : X) : 0 ≤ sweepD m x y := by
  unfold sweepD; positivity
positivity_by sweepD _ _ _ using sweepD_nonneg

lemma sweepD_tri (m : Micro) (x y z : X) : sweepD m x z ≤ sweepD m x y + sweepD m y z := by
  unfold sweepD; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle ..) (by positivity)

lemma sweepD_sq (m : Micro) (x y : X) :
    sweepD m x y ^ 2 = workerClock m * dist x y ^ 2 := by
  rw [sweepD,mul_pow,sq_sqrt (by positivity)]

lemma sweepD_comm (m : Micro) (x y : X) : sweepD m x y = sweepD m y x := by
  unfold sweepD; rw [dist_comm]

end

namespace Echo

variable (x : Echo G L) (m : Micro) (b q y : State G L) {D s : ℝ}

lemma sweeps (hD : 0 ≤ D) :
    sweepD m b (x.dir.ray b D)^2 = D^2 * x.energy m := by
  rw [sweepD_sq,dist_comm,Tits.dist_ray_base _ _ hD,mul_pow, ← speed_eq]
  ring

lemma due_near (hD : 0 < D) :
    |x.due m b q - (sweepD m b y ^ 2 - sweepD m q y ^ 2)/(2*D)| ≤
      sweepD m b q * sweepD m (x.dir.ray b D) y / D + sweepD m b q ^ 2 / (2*D) := by
  rw [due,sweepD_sq,sweepD_sq,sweepD_sq,← mul_sub,mul_div_assoc,
    ← mul_sub, abs_mul, abs_of_pos (workerClock_pos _)]
  refine (mul_le_mul_of_nonneg_left (beta_near_response _ _ _ _ hD)
    (workerClock_pos m).le).trans_eq ?_
  unfold sweepD
  rw [mul_mul_mul_comm (√_), ← sq, sq_sqrt (by positivity)]
  ring

lemma due_short (hD : 0 < D) (hs : 0 ≤ s) (hs' : s < 1) :
    s * (D^2 * x.energy m + sweepD m b q ^ 2 -
        sweepD m q (x.dir.ray b D)^2 / (1-s)) ≤
      2*D * x.due m b (interp b q s) := by
  rw [← speed_eq, sweepD_sq,sweepD_sq,due]
  linear_combination workerClock m * le_beta_short x.dir b q hD hs hs'

end Echo

namespace Arcade

abbrev horizon (a : Arcade m B) := reach B a.u
def slice (_ : Arcade m B) := 1/B^1000
abbrev pulse (a : Arcade m B) := a.slice * a.horizon

lemma horizon_pos (a : Arcade m B) : 0 < a.horizon := by
  have := a.cash.pos; unfold horizon reach; positivity
positivity_by horizon _ using horizon_pos

lemma slice_pos (a : Arcade m B) : 0 < a.slice := by
  have := a.cash.pos; unfold slice; positivity
positivity_by slice _ using slice_pos

lemma pulse_pos (a : Arcade m B) : 0 < a.pulse := by unfold pulse; positivity
positivity_by pulse _ using pulse_pos

lemma slice_lt (a : Arcade m B) : a.slice < 1 := by growth unfold [slice] [a.riches]

variable {a : Arcade m B} (x : Echo G L) (b q y : State G L) {E : ℝ}

/-- Trial against an active bank. -/
lemma active (hy : sweepD m (x.dir.ray b a.horizon) y ≤ a.horizon/B^1000)
    (len : sweepD m b q ^ 2 = a.pulse ^ 2 * E)
    (score : sweepD m b y ^ 2 - sweepD m q y ^ 2 =
      (2*a.horizon * a.pulse - a.pulse ^ 2) * E)
    (size : E ≤ B^2) :
    sweepD m b q ≤ a.u*m.M ^ (0.1 : ℝ) ∧
    a.pulse * (E-extra B) + a.u * B^30 ≤ x.due m b q := by
  have hB := a.cash.pos
  have d : sweepD m b q ≤ a.pulse * B := by
    apply (sq_le_sq₀ (sweepD_nonneg ..) (by positivity)).mp
    rw [len,mul_pow a.pulse B]
    gcongr
  refine ⟨d.trans (by growth unfold [pulse,slice,horizon,reach] [a.data,a.pos]), ?_⟩
  have h := (abs_le.mp (x.due_near m b q y a.horizon_pos)).1
  have sc : (2*a.horizon * a.pulse - a.pulse ^ 2) * E / (2*a.horizon) =
      a.pulse * E - sweepD m b q ^ 2 / (2*a.horizon) := by
    rw [len]
    field_simp
  rw [score,sc] at h
  have : sweepD m b q * sweepD m (x.dir.ray b a.horizon) y / a.horizon +
      2 * (sweepD m b q ^ 2 / (2*a.horizon)) + a.u * B^30 ≤ a.pulse * extra B := by
    growth unfold [extra,pulse,slice,horizon,reach]
      [a.pos,a.riches,d,hy,sweepD_nonneg m b q,sweepD_nonneg m (x.dir.ray b a.horizon) y]
  linear_combination this + h

/-- Trial against the rest. -/
lemma passive {V : ℝ} (hy : sweepD m (x.dir.ray b a.horizon) y ≤ a.horizon/B^1000)
    (len : sweepD m b q ^ 2 = a.horizon ^ 2 * V)
    (gap : sweepD m q y ^ 2 = a.horizon ^ 2 * E)
    (size : E ≤ B^4)
    (var : x.energy m ≤ m.M ^ (0.02 : ℝ)) :
    sweepD m b (interp b q a.slice) ≤ a.u*m.M ^ (0.1 : ℝ) ∧
    a.pulse * ((x.energy m + V - E)/2 - extra B) + a.u * B^30 ≤
      x.due m b (interp b q a.slice) := by
  let z := x.dir.ray b a.horizon
  have hB := a.cash.pos
  have d : sweepD m q y ≤ a.horizon*B^2 := by
    apply (sq_le_sq₀ (sweepD_nonneg ..) (by positivity)).mp
    rw [gap,mul_pow a.horizon, ← pow_mul B]
    exact mul_le_mul_of_nonneg_left size (by positivity)
  have dif : sweepD m q z ≤ sweepD m q y + a.horizon/B^1000 :=
    (sweepD_tri m q y z).trans (add_le_add le_rfl ((sweepD_comm m y z).le.trans hy))
  constructor
  · have short : sweepD m b z ≤ a.horizon * m.M ^ (0.02 : ℝ) := by
      apply (sq_le_sq₀ (sweepD_nonneg ..) (by positivity)).mp
      rw [Echo.sweeps _ _ _ a.horizon_pos.le, mul_pow a.horizon]
      exact mul_le_mul_of_nonneg_left (var.trans (by growth [a.data])) (by positivity)
    refine le_trans ?_ ((sweepD_tri m b z q).trans ?_)
    · unfold sweepD
      rw [dist_comm, dist_interp_left _ _ a.slice_pos.le a.slice_lt.le]
      gcongr
      exact mul_le_of_le_one_left dist_nonneg a.slice_lt.le
    · rw [sweepD_comm m z]
      refine (add_le_add short (dif.trans (add_le_add d le_rfl))).trans ?_
      growth unfold [horizon, reach] [a.data,a.pos]
  · have err : sweepD m q z ^ 2 / (1-a.slice) ≤ a.horizon^2*E + a.horizon^2*extra B := by
      rw [← gap, div_le_iff₀ (by linarith [a.slice_lt])]
      refine (pow_le_pow_left₀ (sweepD_nonneg ..) dif 2).trans ?_
      have : 2*sweepD m q y*(a.horizon/B^1000) + (a.horizon/B^1000)^2 +
          a.slice * (sweepD m q y ^ 2 + a.horizon^2*extra B) ≤ a.horizon^2*extra B := by
        growth unfold [extra,slice] [d, a.riches, a.horizon_pos,sweepD_nonneg m q y]
      linear_combination this
    have sc := x.due_short m b q a.horizon_pos a.slice_pos.le a.slice_lt
    rw [len] at sc
    apply le_of_mul_le_mul_left _ (show 0 < 2*a.horizon by positivity)
    have : 2 * a.horizon * a.u * B^30 ≤ a.slice * a.horizon^2 * extra B := by
      growth unfold [extra,slice,horizon,reach] [a.pos,a.riches]
    unfold z at err
    unfold pulse
    linear_combination sc + a.slice * err + this

end Arcade
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
