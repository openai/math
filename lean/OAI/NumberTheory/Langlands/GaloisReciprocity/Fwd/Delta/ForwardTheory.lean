module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Model.Tight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular.Payment
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
import Mathlib.Tactic.LinearCombination

/-!
# Deducing probe theory

From generic price facts (`Credit` etc.), derive the probe theory.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

open ArithmeticIntersections
open Probe (Index)

variable {R : Arith} {L : ℝ}

namespace Model

variable [LengthComplete R.G] {q : Probe L} {P : PrimePlaces R} {U : Set Nat.Primes}
  {t : SlotScalar R L} (h : Model q P U t)

include h

private theorem high_ratio :
    ∀ᶠ i in q.flt, rk (t.highSlot q i) / (q.high i).mass = t.mult := by
  filter_upwards [h.probe.fit h.tape.width_pos] with i hi
  rw [SlotScalar.highSlot, h.tape.rk_slot hi.le, mul_div_cancel_right₀ _ (q.high i).mass_pos.ne']

theorem density_high : q.density (t.highSlot q) = t.mult :=
  (tendsto_const_nhds.congr' (h.high_ratio.mono fun _ hi => hi.symm)).limUnder_eq

theorem efficient_high : t.Efficient q (t.highSlot q) :=
  ⟨.of_forall fun _ => le_rfl, by rw [h.density_high]; exact h.cheap⟩

variable {x : Index → t.base.Cut}

theorem density (hx : t.Test q x) :
    Tendsto (fun i => rk (x i) / (q.high i).mass) q.flt (𝓝 (q.density x)) := by
  refine bounded_ultralimit (a := 0) (b := t.mult) ?_
  filter_upwards [h.high_ratio, hx] with i hi hxi
  exact ⟨div_nonneg (rk_nonneg _) (q.high i).mass_pos.le,
    (div_le_div_of_nonneg_right (rk_mono hxi) (q.high i).mass_pos.le).trans hi.le⟩

private theorem cheap_test (hx : t.Test q x) {b : ℝ} (hb : q.Affordable t.base x b) :
    (q.schedule t.base).Cheap x b := by
  apply h.credit.cheap x b _ hb
  have h₀ := (h.density hx).mul h.probe.mass
  rw [mul_zero] at h₀
  exact h₀.congr (fun i => div_mul_cancel₀ _ (q.high i).mass_pos.ne')

theorem cap_le (hx : t.Test q x) {b : ℝ} (hb : q.Affordable t.base x b) :
    (q.schedule t.base).cap x ≤ b :=
  h.credit.reg.cap_le (h.cheap_test hx hb)

private theorem cheap_high : (q.schedule t.base).Cheap (t.highSlot q)
    ((q.schedule t.base).cap (t.highSlot q)) := by
  rw [h.tight, h.tape.rk_top, mul_comm]
  exact h.cheap_test h.efficient_high.test h.cheap

/-! ### Samples -/

private def sam (_h : Model q P U t) (B : Box L) (i : Index) : Sample t.base.Cut :=
  sample q P t.base i (q.samples U B i) (q.depth B i)


private theorem good (B : Box L) :
    ∀ᶠ i in q.flt, (h.sam B i).Good ((q.schedule t.base).tariff i) := by
  filter_upwards [h.probe.lens U B] with i hi
  exact h.credit.samples _ _ _ fun p hp => ⟨Probe.sample_mem hp, (hi p hp).pos⟩

variable {B C : Box L}

private theorem strict_slot (hB : B.mass < t.width) :
    ∀ᶠ i in q.flt, (h.sam B i).overlap (t.highSlot q i) (t.slot B) =
      (h.sam B i).total * rk (t.highSlot q i) := by
  filter_upwards [h.probe.lens U B, h.probe.fit h.tape.width_pos] with i hi hf
  refine h.credit.strict _ _ _ (fun p hp => ⟨Probe.sample_mem hp, (hi p hp).pos⟩) _ _ ?_
  exact fun p hp => h.tape.lens (Probe.sample_mem hp) (by rw [abs_neg, abs_one])
    hf.le hB.le (hi p hp)

private theorem total_limit (B : Box L) :
    Tendsto (fun i => (h.sam B i).total * (q.high i).mass) q.flt (𝓝 B.mass) := by
  refine (h.probe.depth_mass h.horizon B).congr fun i => ?_
  dsimp only [sam, sample]
  rw [Probe.beta, ← div_div, div_mul_cancel₀ _ (q.high i).mass_pos.ne']

private theorem total_rank (hx : t.Test q x) (B : Box L) :
    Tendsto (fun i => (h.sam B i).total * rk (x i)) q.flt
      (𝓝 (B.mass * q.density x)) := by
  refine ((h.total_limit B).mul (h.density hx)).congr fun i => ?_
  rw [mul_assoc, mul_div_cancel₀ _ (q.high i).mass_pos.ne']

theorem pay (hx : t.Test q x) (hB : B.mass < t.width) {v} (hv : v ≤ t.slot B) :
    ∃ r, Tendsto (fun i => q.overlap P U t.base B i (x i) v) q.flt (𝓝 r) ∧
      r ≤ (q.schedule t.base).delta x v := by
  let f := fun i => (h.sam B i).overlap (x i) v
  obtain ⟨b, hb⟩ := exists_gt (B.mass * q.density (t.highSlot q))
  have hlim : Tendsto f q.flt (𝓝 (limUnder q.flt f)) := by
    refine bounded_ultralimit (a := 0) (b := b) ?_
    filter_upwards [hx, h.good B, h.strict_slot hB,
      (h.total_rank h.efficient_high.test B).eventually (gt_mem_nhds hb)]
      with i hxi hg hs hb
    refine ⟨(mul_nonneg hg.nonneg (rk_nonneg _)).trans (hg.lower ..), ?_⟩
    have hl := hg.left (x i) (t.highSlot q i) v
    have hr := hg.right (t.highSlot q i) v (t.slot B)
    rw [gap_eq_zero.mpr hxi, mul_zero, add_zero] at hl
    rw [gap_eq_zero.mpr hv, mul_zero, add_zero, hs] at hr
    exact hl.trans (hr.trans hb.le)
  obtain ⟨d, hd⟩ := exists_gt B.mass
  refine ⟨_, hlim, h.credit.reg.payment (h.sam B) (h.good B) (C := d) ?_ h.cheap_high hx ?_ hlim⟩
  · exact (h.total_limit B).eventually (ge_mem_nhds hd)
  · filter_upwards [h.probe.apart B, h.probe.fit (sub_pos.mpr hB)] with i hi hm
    exact ((h.tape.apart_disjoint hi (le_sub_iff_add_le.mp hm.le)).mono_right hv).eq_bot

theorem le_slot (hx : t.Test q x) (hB : B.mass < t.width) :
    B.mass * q.density x ≤ (q.schedule t.base).delta x (t.slot B) := by
  obtain ⟨r, hr, hle⟩ := h.pay hx hB le_rfl
  refine (le_of_tendsto_of_tendsto (h.total_rank hx B) hr ?_).trans hle
  filter_upwards [hx, h.good B, h.strict_slot hB] with i hxi hg hs
  change _ ≤ (h.sam B i).overlap (x i) (t.slot B)
  have hl := hg.left (t.highSlot q i) (x i) (t.slot B)
  rw [hs, gap, inf_eq_right.mpr hxi] at hl
  linear_combination hl

private theorem pair_le_cap (x : Index → t.base.Cut) (hp : Partners t.width B C) :
    (q.schedule t.base).delta x (t.slot B) + (q.schedule t.base).delta x (t.slot C) ≤
      (q.schedule t.base).cap x := by
  have gain := h.credit.reg.delta_gain x
  have h₂ := gain.supermod (t.slot B) (t.slot C)
  rwa [h.tape.partners_top hp, h.credit.reg.delta_top,
    (h.tape.partners_disjoint hp).eq_bot, gain.bot, add_zero] at h₂

theorem le_cap (hx : t.Test q x) :
    t.width * q.density x ≤ (q.schedule t.base).cap x := by
  obtain ⟨B, hb⟩ := exists_small h.tape.bw h.tape.width_pos
  obtain ⟨C, hp⟩ := exists_partner hb
  rw [← hp.2, add_mul]
  exact (add_le_add (h.le_slot hx hb) (h.le_slot hx hp.right_lt)).trans (h.pair_le_cap x hp)

theorem slot (hx : t.Efficient q x) (hB : B.mass < t.width) :
    (q.schedule t.base).delta x (t.slot B) = B.mass * q.density x := by
  refine le_antisymm ?_ (h.le_slot hx.test hB)
  obtain ⟨C, hp⟩ := exists_partner hB
  have h₁ := (h.pair_le_cap x hp).trans (h.cap_le hx.test hx.affordable)
  rw [← hp.2] at h₁
  linear_combination h₁ + h.le_slot hx.test hp.right_lt

theorem split (hx : t.Efficient q x) (hp : Partners t.width B C) :
    Split ((q.schedule t.base).delta x) (t.slot B) (t.slot C) := by
  rw [Split, h.tape.partners_top hp, h.credit.reg.delta_top,
    h.slot hx hp.left_lt, h.slot hx hp.right_lt, ← add_mul, hp.2]
  exact le_antisymm (h.cap_le hx.test hx.affordable) (h.le_cap hx.test)

theorem laws : t.ProbeLaws q P U where
  reg := h.credit.reg
  density := h.density
  density_high := h.density_high
  efficient_high := h.efficient_high
  cap_le hx hb := h.cap_le hx hb
  payment hx _ hb _ hv := h.pay hx hb hv
  le_cap := h.le_cap
  le_slot hx _ hb := h.le_slot hx hb
  slot hx _ hb := h.slot hx hb
  split hx _ _ hp := h.split hx hp

end Model

/-- Derivation from generic arithmetic inputs. -/
theorem theory_of_credit [LengthComplete R.G] {q : Probe L} (hq : q.Valid)
    {U : Set Nat.Primes} (hU : Horizon U) {P : PrimePlaces R}
    (credit : ∀ A : R.Bundle, A.Neutral → Credit q P U A)
    (project : ∀ {A A' : R.Bundle}, A.Neutral → A'.Neutral →
      ∀ {f : Mor A.gen A'.gen}, A.Integral A' f → f.Epic →
        Projects f.push f.pull (q.schedule A) (q.schedule A')) :
    q.Theory P U where
  laws ht hc := Model.laws ⟨hq, hU, credit _ ht.neutral, ht, hc⟩
  projects hA hA' _ hi he _ _ hx _ hr hw _ hv :=
    (project hA hA' hi he).delta_restrict hx hv hr hw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
