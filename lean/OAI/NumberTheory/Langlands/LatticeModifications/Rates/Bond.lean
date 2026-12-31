module

public import OAI.NumberTheory.Langlands.LatticeModifications.DeskPractice
public import OAI.NumberTheory.Langlands.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Arcade

import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.Probability.Moments.Basic

/-!
# Echo-priced coupons

Tie a coupon to an echo's score at the threshold corresponding to a
specified quota weight. (This is a Chernoff calibration, so only gives
an upper bound on its actual earned mass.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open EN Real

variable {K : LabelKit} {G : Geo K} {A : Lab K}

namespace Echo

variable (x : Echo G A) (m : Micro)

/-- Physical price against an echo held. -/
def due (y z : State G A) := workerClock m * beta x.dir y z

@[simp] lemma due_self (y : State G A) : x.due m y y = 0 := by simp [due]

lemma due_add (y z b : State G A) :
    x.due m y z + x.due m z b = x.due m y b := by
  rw [due,due,due, ← mul_add,beta_add]

def stake (L : ℝ) : Stake G A :=
  ⟨(x.scale (workerClock m)).dir, workerClock m * (L + x.energy m / 2)⟩

lemma stake_fee (L : ℝ) (y z : State G A) : (x.stake m L).fee y z = x.due m y z := by
  simp only [Stake.fee,stake,due,beta, RayBeam.dir_busemann_scale,
    abs_of_pos (workerClock_pos m), mul_neg]

lemma tax (L : ℝ) : (x.stake m L).tax = -workerClock m * L := by
  simp only [stake, Stake.tax, RayBeam.speed, RayBeam.scale, energy]
  ring

end Echo

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}

def Bond (q : Vocalist F p C) (m : Micro) (x : Echo q.geo A) (L : ℝ) (s : q.vox.cuts A) :=
  s ≤ (q.vox.score x).ge (L + x.energy m / 2)

namespace Bond

variable [BT.AptAPI.{0}] {q : Vocalist F p C} {m : Micro} {x : Echo q.geo A}
  {L : ℝ} {s : q.vox.cuts A}

theorem cut (h : Bond q m x L s) (hq : q.Valid) : s ≤ (x.stake m L).cut q.vocal := by
  simp only [Echo.stake,Stake.cut,hq.vocal.score_scale,Score2.toScore_scale,
    abs_of_pos (workerClock_pos m), Score.ge_scale _ (workerClock_pos m),
    mul_div_cancel_left₀ _ (workerClock_pos m).ne']
  exact h

open ProbabilityTheory in
theorem size (h : Bond q m x L s) (hq : q.Valid) : rk s ≤ quota m L := by
  refine (rk_mono h).trans ?_
  change rk ((q.vocal.score x.dir).ge _) ≤ _
  rw [← Score.law_real_Ici, hq.vocal.law]
  refine (measure_ge_le_exp_mul_mgf (X := id) _ (workerClock_pos m).le
    (integrable_exp_mul_gaussianReal _)).trans ?_
  rw [mgf_id_gaussianReal, ← exp_add, coe_toNNReal _ (by positivity), x.speed,
    quota, exp_le_exp, Echo.energy]
  exact le_of_eq (by ring)

variable [TangentAPI.{0,0}] [ResidueKit.{0}]
  {B : ℝ} {a : Arcade m B}
  {y z : State q.geo A}
  {D E : FB C}

lemma cover (h : Bond q m x L s) (hq : q.Valid)
    {Q : FG C} {M : LForm Q} {b : M.Cell}
    (d : Portrait (q.vocal.draw y) D) (e : Portrait b E)
    {f : Mor (q.rep.fiber.wire A) Q}
    {c l R : ℝ} (hf : CForm.Integral (q.vocal.draw y).val b.val f)
    (hz : CForm.Integral (shift (q.vocal.draw z) (-c)).val b.val f)
    (hR : a.Range R) (short : √(workerClock m) * dist y z ≤ a.u * R)
    (cost : l + c + a.tick ≤ x.due m y z)
    {H : ℝ} (hH : 0 ≤ H) :
    Sealed (d.freight e hf H s) l (a.u * a.tip R * quota m L) := by
  let := hq.scalar
  refine ((x.stake m L).sealed hq.studio (h.cut hq) d e hf hz hH
    (a.tilt_pos hR) (m := a.tick) ?_).weaken le_rfl ?_
  · rw [x.stake_fee]; linarith only [cost]
  rw [x.tax]; exact a.bill_div hR dist_nonneg short

lemma exhibit (h : Bond q m x L s) (hq : q.Valid)
    (d : Portrait (q.vocal.draw y) D) (e : Portrait (q.vocal.draw z) E)
    {f : Mor (q.rep.fiber.wire A) (q.rep.fiber.wire A)}
    (hy : CForm.Integral (q.vocal.draw y).val (q.vocal.draw y).val f)
    (hz : CForm.Integral (q.vocal.draw z).val (q.vocal.draw z).val f)
    {ε c v R : ℝ}
    (hex : Exhibit a.H (e.freight e (hz.seq hz) a.H s) (rk s) 0 ε)
    (hf : CForm.Integral (shift (q.vocal.draw y) c).val (q.vocal.draw z).val f)
    (hR : a.Range R) (short : √(workerClock m) * dist y z ≤ a.u * R)
    (hv : 0 ≤ v)
    (cost : x.due m y z - c + a.tick ≤ v) :
    Exhibit a.H (d.freight d hy a.H s) (rk s) v (ε + a.u * a.tip R * quota m L) := by
  let := hq.scalar
  refine ((x.stake m L).deliver hq.studio (h.cut hq) d e hy hz hex hf a.Hpos.le hv
      (a.tilt_pos hR) (m := a.tick) (by rwa [x.stake_fee])).weaken le_rfl
      (add_le_add le_rfl ?_)
  rw [x.tax]; exact a.bill_div hR dist_nonneg short

end Bond
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
