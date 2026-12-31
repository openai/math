module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
import OAI.NumberTheory.Langlands.LatticeModifications.RatesRoll
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Tour: limiting vote calculation

Each leaf-job contribution is a panel-specific coefficient multiplying
the low voltage vote. Summed coefficients recover the chip width times
the portion marked by the chosen worker bits.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

open Finset

/-- Effective donation width multiplying a panel vote. -/
def width (j : LeafJob S.chassis) (a : S.clock.Panel) : ℝ :=
  ∑ r : j.Row, (j.wt r * j.amp * Real.exp (-j.shift r)) *
    if S.clock.reads a = S.chassis.summand j.m j.l r then 1 else 0

lemma width_mem (j : LeafJob S.chassis) (a : S.clock.Panel) :
    width S j a ∈ Set.Icc 0 j.aperture := by
  rw [width, j.aperture_eq]
  refine ⟨sum_nonneg fun r _ => ?_, sum_le_sum fun r _ => ?_⟩
  all_goals
    have : 0 ≤ j.wt r * j.amp * Real.exp (-j.shift r) :=
      mul_nonneg (mul_nonneg (j.wt_pos _).le j.amp_pos.le) (Real.exp_pos _).le
    split <;> simp [this]

private lemma width_worker (x : Chip) (m : Micro) (w : m.Worker) (score : ℝ)
    (a : S.clock.Panel) :
    width S ⟨x, m, some w, score⟩ a =
      S.clock.variantPaid x m w * Fintype.card S.clock.Variant := by
  refine (S.chassis.sum_worker x m w
    (fun _ b => if S.clock.reads a = b then 1 else 0)).trans ?_
  simp

lemma width_worker_mem (x : Chip) (m : Micro) (w : m.Worker) (score : ℝ)
    (a : S.clock.Panel) :
    width S ⟨x, m, some w, score⟩ a ∈ Set.Icc (x.width * m.frac w)
      (x.width * m.frac w * (1 + Real.exp (-m.M))) := by
  rw [width_worker]
  obtain ⟨hl, hu⟩ := S.clock.variantPaid_spec x m w
  have hk : 0 < (Fintype.card S.clock.Variant : ℝ) := by positivity
  unfold ClockData.variantWidth at hl hu
  exact ⟨(div_le_iff₀ hk).mp hl, (le_div_iff₀ hk).mp (hu.trans_eq (div_mul_eq_mul_div ..))⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma donation_eq (j : LeafJob S.chassis) (t : S.clock.Color) (a : S.clock.Panel) :
    donation S j t a = width S j a * S.clock.vote t a := by
  simp only [donation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases j with ⟨x, m, _ | w, score⟩
  · rw [width, sum_mul]
    refine sum_congr rfl fun r _ => ?_
    simp [voice, Chassis.variant, ClockData.variantColor]
  · rw [width_worker]
    refine (S.chassis.sum_worker x m w
      (fun v b => voice S b (S.clock.variantColor t v) a)).trans ?_
    have h := congrFun (S.clock.vote_total t) a
    simp only [Finset.sum_apply] at h
    simp [voice, h, mul_assoc]

lemma norm_donation_le (j : LeafJob S.chassis) (t : S.clock.Color) :
    ‖donation S j t‖ ≤ j.aperture * ‖S.clock.vote t‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg j.aperture_nonneg (norm_nonneg _))).mpr
  intro a
  rw [donation_eq, norm_mul, Real.norm_of_nonneg (width_mem S j a).1]
  exact mul_le_mul (width_mem S j a).2 (norm_le_pi_norm _ _) (norm_nonneg _) j.aperture_nonneg

set_option backward.isDefEq.respectTransparency.types false in
lemma sum_width_mem (x : Chip) (m : Micro) (b : TrimBits) (score : m.Leaf → ℝ)
    (a : S.clock.Panel) :
    let u := x.width * b.work.widthAt m
    (∑ l ∈ b.leaves m, width S ⟨x, m, l, score l⟩ a) ∈
      Set.Icc u (S.chassis.aperture x m none + u * (1 + Real.exp (-m.M))) := by
  have h :
      (if b.has m none then width S ⟨x, m, none, score none⟩ a else 0) ∈
      Set.Icc (0 : ℝ) (S.chassis.aperture x m none) := by
    split
    · exact width_mem ..
    · exact ⟨le_rfl, S.chassis.aperture_nonneg ..⟩
  dsimp only
  rw [TrimBits.leaves, sum_filter, Fintype.sum_option, WorkerSet.widthAt, mul_sum, sum_mul]
  constructor
  · refine (le_add_of_nonneg_left h.1).trans (add_le_add le_rfl (sum_le_sum fun w _ => ?_))
    simp only [TrimBits.has]
    split
    · exact (width_worker_mem ..).1
    · simp
  · refine add_le_add h.2 (sum_le_sum fun w _ => ?_)
    simp only [TrimBits.has]
    split
    · exact (width_worker_mem ..).2
    · simp

variable {I : Type*} {U : UFrame I} {m : I → Micro}

lemma tendsto_sum_width (x : Chip) (hm : BigMicro U m) (b : TrimBits)
    (score : ∀ i, (m i).Leaf → ℝ) (a : S.clock.Panel) :
    Tendsto (fun i => ∑ l ∈ b.leaves (m i), width S ⟨x, m i, l, score i l⟩ a)
      U.f (𝓝 (x.width * b.work.width)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun i => (sum_width_mem ..).1) (fun i => (sum_width_mem ..).2)
  · exact (b.work.tendsto_widthAt hm).const_mul _
  · have h := (hm.aperture_scan S.chassis x).add
      (((b.work.tendsto_widthAt hm).const_mul x.width).mul
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hm).const_add 1))
    rw [add_zero, mul_one, zero_add] at h
    exact h

/-- For one chip at converging colors. -/
lemma tendsto_sum_donation (x : Chip) (hm : BigMicro U m) (b : TrimBits)
    {t : I → S.clock.Color} {t₀} (ht : Tendsto t U.f (𝓝 t₀))
    (score : ∀ i, (m i).Leaf → ℝ) :
    Tendsto (fun i => ∑ l ∈ b.leaves (m i), donation S ⟨x, m i, l, score i l⟩ (t i))
      U.f (𝓝 ((x.width * b.work.width) • S.clock.vote t₀)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  simp only [Finset.sum_apply, donation_eq, ← sum_mul]
  exact (tendsto_sum_width S x hm b score a).mul
    (tendsto_pi_nhds.mp ((S.clock.continuous_vote.tendsto _).comp ht) a)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
