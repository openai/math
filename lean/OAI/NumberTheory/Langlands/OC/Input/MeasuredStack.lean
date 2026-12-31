module

public import OAI.NumberTheory.Langlands.OC.Localization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Meridian
import OAI.NumberTheory.Langlands.OC.Mat.BipMat
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Calibration and budgets at the measured place

For a nonnegative budget t[v], clear the matrix (I,M) by a nonzero
scalar a tuned at v. The scalar graph specializes horizontally and
is rational; these are precisely the hypotheses needed to use
Meridian.stack with the height estimate supplied by clearing.

This combines the two stacking steps of the manuscript (deducing
arbitrary heights, then proving integrality).
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace Input

open Arith Divisor

variable {s : Scale} {F : LField} {R : Arith} (d : Input s F R)
variable {A B C A' B' : Syntax} {M N : Mat (A.space s) (B.space s) F} {x y : s.ι → F}

lemma neutral_obj [R.NeutralTensor] (A) : (d.obj A).Neutral := by
  induction A using Syntax.ind with
  | unit => exact NeutralTensor.unit
  | reg => exact d.neutral
  | bip _ _ _ a b => exact a.bip b
  | tensor _ _ a b => exact a.tensor b

abbrev pole (t : ℝ) := single s d.v.toPlace t

lemma pole_deg (t) : (d.pole t).deg = d.place.weight * t := by
  rw [pole, deg_single, d.weight]

abbrev margin (t : ℝ) := horizon s F (d.pole t).deg

variable [AdeleBoxBound] {t : ℝ}

lemma measured_clear (ht : 0 ≤ t) (h : M.Budget (d.pole t)) :
    ∃ a : s.ι → F, (∀ i, a i ≠ 0) ∧
      (Mat.scalar a).Budget (d.margin t - d.pole t) ∧
      (d.stamp a).IsIso ∧ Meridian (d.stamp a) (-d.place.twist t) ∧
      ((-(d.obj A).rank * (d.pole t).deg : ℝ) : EReal) ≤
        ((d.obj A).bip (d.obj B)).d (d.frac A B (a • M)).graph := by
  obtain ⟨a,ne,b,c⟩ := h.clear d.v ht le_rfl
  obtain ⟨u,hu⟩ := exists_gt (d.pole t).deg
  obtain ⟨z,e,bz,_,cal⟩ := c u hu
  have eq : d.stamp a = d.val z := (d.stamp_congr b.admissible e).trans
    (d.agree (A := .unit) (B := .unit) bz.integral)
  refine ⟨a,ne,b,?_,?_,?_⟩
  · rw [eq]
    exact d.nonzero _ bz.integral (e.mono fun i h' ↦ h' ▸ ne i)
  · rw [eq]
    refine Place.meridian ht ?_ fun h' ↦ d.calibrate z bz.integral t h' cal
    exact Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le
      (d.height (A := .unit) (B := .unit) bz)).ne'
  · apply le_of_tendsto (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul
      (show Tendsto id (𝓝[>] (d.pole t).deg) _ from tendsto_id'.mpr nhdsWithin_le_nhds)))
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨z',e',_,bm,_⟩ := c u hu
    rw [d.frac_congr (N := z' • M) (b.smul h).admissible, d.agree bm.integral]
    · exact d.height bm
    · exact e'.mono fun i k ↦ congrArg (· • M i) k

theorem measured_budget [R.NeutralTensor] (ht : 0 ≤ t) (h : M.Budget (d.pole t)) :
    (d.obj A).Budget (d.obj B) (d.frac A B M) (d.place.twist t) := by
  have e := h.grade
  let S : Mat (A.space s) ((A.bip B e).space s) F :=
    Mat.inl (A.space s) (B.space s) + M.seq (.inr _ _)
  have p : S.Budget (d.pole t) := by
    refine ((Mat.budget_inl F e).mono ((single_nonneg _).mpr ht)).add ?_
    simpa only [add_zero] using h.seq (Mat.budget_inr F e)
  let l := Mat.fst (R := F) (A.space s) (B.space s)
  let r := Mat.snd (R := F) (A.space s) (B.space s)
  have hl := (Mat.under_fst F e).integral
  have hr := (Mat.under_snd F e).integral
  have fst : S.seq l = .id _ := by
    rw [Mat.add_seq, Mat.bip_inl_fst, Mat.seq_assoc, Mat.bip_inr_fst, Mat.seq_zero, add_zero]
  have snd : S.seq r = M := by
    rw [Mat.add_seq, Mat.bip_inl_snd, Mat.seq_assoc, Mat.bip_inr_snd, Mat.seq_id, zero_add]
  have fl : d.frac (A.bip B e) A l = bip.fst := (d.agree hl).trans (d.law.fst A B e)
  have fr : d.frac (A.bip B e) B r = bip.snd := (d.agree hr).trans (d.law.snd A B e)
  obtain ⟨a,_,ba,iso,m,k⟩ := d.measured_clear ht p
  rw [← neg_neg (d.place.twist t)]
  apply m.stack iso (g := d.frac A (A.bip B e) (a • S))
  · rw [← fl, d.frac_smul ba.admissible p.admissible, Mor.seq_assoc,
      ← d.frac_seq p.admissible hl.admissible, fst, d.frac_id, Mor.seq_aid]
  · rw [← fr, d.frac_smul ba.admissible p.admissible, Mor.seq_assoc,
      ← d.frac_seq p.admissible hr.admissible, snd]
  · rw [Bundle.deg_twist, (d.neutral_obj A).deg, zero_add, Twist.deg_neg,
      Place.deg_twist, ← d.pole_deg, mul_comm, mul_neg, ← neg_mul]
    exact k

end Input
end OAI.NumberTheory.Langlands.OC
