module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade.Sight
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Volume
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Bose.LiquidSigma
public import OAI.NumberTheory.Langlands.Bose.Squeeze
import OAI.Analysis.Langlands.Square.Slice
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Blade mass toolkit
-/

@[expose] public section

noncomputable section

/-!
## Horizontal scale and the Bose measure
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose _root_.MeasureTheory Filter Topology

abbrev Glass := ℝ × ℂ

/-- Infinite-scale plate measure. -/
abbrev film : Measure Glass := volume.prod slice

/-- Coordinates with reversed seam orientation. -/
def lens (T : ℝ) : Space → Glass := squeeze (-T)

@[simp] lemma lens_fst (T : ℝ) (p : Space) : (lens T p).1 = -(T * p.fst) := neg_mul ..
@[simp] lemma lens_snd (T : ℝ) (p : Space) : (lens T p).2 = p.snd := rfl
@[fun_prop] lemma continuous_lens (T : ℝ) : Continuous (lens T) := continuous_squeeze _

/-- Normalized integral at horizontal scale T and depth d. -/
def readout (T d : ℝ) (f : Glass → ℝ) :=
  T * ∫ p, f (lens T p) ∂beta d

/-- Upper bound on the readout, including integrability. -/
structure Deck (T d : ℝ) (f : Glass → ℝ) (a : ℝ) : Prop where
  pos : 0 < T
  integrable : Integrable (f ∘ lens T) (beta d)
  le : readout T d f ≤ a

namespace Deck
variable {T d a b : ℝ} {f g : Glass → ℝ}

theorem add (h : Deck T d f a) (j : Deck T d g b) :
    Deck T d (fun p => f p + g p) (a + b) :=
  ⟨h.pos, h.integrable.add j.integrable, by
    unfold readout
    change T * (∫ p, (f ∘ lens T) p + (g ∘ lens T) p ∂beta d) ≤ _
    rw [integral_add h.integrable j.integrable, mul_add]
    exact add_le_add h.le j.le⟩

theorem trans (h : Deck T d f a) (hab : a ≤ b) : Deck T d f b :=
  ⟨h.pos, h.integrable, h.le.trans hab⟩

theorem scale {c : ℝ} (h : Deck T d f a) (hc : 0 ≤ c) :
    Deck T d (fun p => c * f p) (c * a) :=
  ⟨h.pos, h.integrable.const_mul c, by
    unfold readout
    rw [integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.le hc⟩

theorem mono_int (h : Deck T d f a) (hi : Integrable (g ∘ lens T) (beta d))
    (hle : ∀ p, g p ≤ f p) : Deck T d g a :=
  ⟨h.pos, hi, (mul_le_mul_of_nonneg_left (integral_mono hi h.integrable (fun _ => hle _))
    h.pos.le).trans h.le⟩

theorem mono (h : Deck T d f a) (hg : Measurable g) (nn : ∀ p, 0 ≤ g p)
    (hle : ∀ p, g p ≤ f p) : Deck T d g a := by
  refine h.mono_int (h.integrable.mono' ?_ (Eventually.of_forall fun p => ?_)) hle
  · exact (hg.comp (continuous_lens T).measurable).aestronglyMeasurable
  · rw [Function.comp_apply, Real.norm_of_nonneg (nn _)]
    exact hle _

theorem readout (h : Deck T d f a) : Deck T d f (Solar.readout T d f) :=
  ⟨h.pos, h.integrable, le_rfl⟩

theorem neg (h : Deck T d f a) :
    Deck T d (fun p => -f p) (- Solar.readout T d f) :=
  ⟨h.pos, h.integrable.neg, by simp [Solar.readout, integral_neg]⟩

end Deck

variable [BetaAPI] {T d a : ℝ} {f : Glass → ℝ}

theorem deck_of_liquid (ht : 0 < T) (hd : 0 < d) (nn : ∀ p, 0 ≤ f p)
    (hi : Integrable (f ∘ lens T) liquid3)
    (hle : T * (∫ p, f (lens T p) ∂liquid3) ≤ a) : Deck T d f a := by
  refine ⟨ht, hi.mono_measure (BetaAPI.le_liquid3 hd),
    (mul_le_mul_of_nonneg_left ?_ ht.le).trans hle⟩
  exact integral_mono_measure (BetaAPI.le_liquid3 hd)
    (Eventually.of_forall fun p => nn _) hi

theorem Massing.deck (h : Massing film f a) (nn : ∀ p, 0 ≤ f p)
    (ht : 0 < T) (hd : 0 < d) : Deck T d f a := by
  have hi := h.integrable
  have ht' := neg_ne_zero.mpr ht.ne'
  apply deck_of_liquid ht hd nn (integrable_squeeze ht' hi)
  rw [film, ← slice_liquidDensity] at hi
  have he := liquidDensity.integral_squeeze ht' hi
  rw [abs_neg, abs_of_pos ht, bulk_liquidDensity, smul_eq_mul] at he
  rw [lens, he, ← h.value]
  refine integral_mono_measure ?_ (Eventually.of_forall nn) h.integrable
  simpa [AxialDensity.scaled_zero] using liquidDensity.scaled_le (-T)

theorem deck_integrable (h : Integrable f film) (ht : 0 < T) (hd : 0 < d) :
    Deck T d f (readout T d f) :=
  ⟨ht, (integrable_squeeze (neg_ne_zero.mpr ht.ne') h).mono_measure
    (BetaAPI.le_liquid3 hd), le_rfl⟩

/-- Signed convergence as T grows, depth first. -/
theorem Massing.eventually_deck (h : Massing film f a) {c : ℝ} (hc : a < c) :
    ∀ᶠ T in atTop, ∀ᶠ d in atTop, Deck T d f c := by
  have ts := tendsto_squeeze (t := fun T => -T) (l := atTop) h.integrable
    (by simpa using tendsto_abs_atTop_atTop)
  rw [h.value] at ts
  filter_upwards [ts.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with T hc' ht
  have hl : T * (∫ p, f (lens T p) ∂liquid3) < c := by
    simpa [abs_of_pos ht, lens] using hc'
  have hi : Integrable (f ∘ lens T) liquid3 :=
    integrable_squeeze (neg_ne_zero.mpr ht.ne') h.integrable
  filter_upwards [((BetaAPI.tendsto hi).const_mul T).eventually (gt_mem_nhds hl),
    eventually_gt_atTop 0] with d hd hd'
  exact (deck_integrable h.integrable ht hd').trans (le_of_lt hd)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar

/-!
## Slice mass in blade bands
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade

open Analysis.Langlands

open Bose Square _root_.MeasureTheory Filter Set Real

variable (b : Blade)

@[fun_prop] theorem continuous_u : Continuous b.u := continuous_proj _
@[fun_prop] theorem continuous_v : Continuous b.v := continuous_proj _
@[fun_prop] theorem continuous_rim : Continuous b.rim := by unfold rim; fun_prop
@[fun_prop] theorem continuous_pulse : Continuous b.pulse := by unfold pulse; fun_prop
@[fun_prop] theorem measurable_pulse : Measurable b.pulse := b.continuous_pulse.measurable

/-- Tail envelope in the projection coordinate. -/
def tail (t : ℝ) (z : ℂ) : ℝ := if t ≤ b.u z then b.u z else 0

lemma tail_nonneg {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : 0 ≤ b.tail t z := by
  unfold tail; split
  · exact ht.trans ‹_›
  · exact le_rfl

lemma tail_meas (t : ℝ) : Measurable (b.tail t) :=
  Measurable.ite (measurableSet_le measurable_const b.continuous_u.measurable)
    b.continuous_u.measurable measurable_const

private def factor := ∫ a, max (b.u (dir a)) 0 ^ 2 ∂ω

private lemma factor_ok :
    Massing ω (fun a => max (b.u (dir a)) 0 ^ 2) b.factor ∧ b.factor ≤ 1 := by
  have h : ∀ᵐ a ∂ω, max (b.u (dir a)) 0 ^ 2 ≤ 1 := by
    filter_upwards [ae_arc] with a ha
    exact pow_le_one₀ (le_max_right ..) (max_le ((proj_le_D ..).trans (D_dir ha).le)
      zero_le_one)
  have hi : Integrable (fun a => max (b.u (dir a)) 0 ^ 2) ω := by
    refine (integrable_const (1:ℝ)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      fun_prop
    · filter_upwards [h] with a ha
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨.of_integrable hi, ?_⟩
  simpa [factor] using integral_mono_ae hi (integrable_const (1:ℝ)) h

private theorem rayTail {t : ℝ} (ht : 0 < t) (a : Square.Angle) :
    Massing volume (fun s => b.tail t (coord (a,s)) / Square.radius (a,s) ^ 2)
      (t⁻¹ * max (b.u (dir a)) 0 ^ 2) := by
  let k := b.u (dir a)
  have eq (s : ℝ) : b.u (coord (a,s)) = k / exp s := by
    rw [coord, u, proj_smul]
    simp only [Square.radius, exp_neg]
    rw [div_eq_inv_mul]; rfl
  change Massing _ _ (t⁻¹ * max k 0 ^ 2)
  rcases le_or_gt k 0 with hk | hk
  · rw [max_eq_right hk]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    refine Massing.zero.congr fun s => ?_
    rw [tail, eq, ite_eq_right, zero_div]
    exact ((div_nonpos_of_nonpos_of_nonneg hk (exp_pos s).le).trans_lt ht).not_ge
  rw [max_eq_left hk.le]
  let c := log (k/t)
  have hc : exp c = k/t := exp_log (div_pos hk ht)
  have h : Massing volume ((Iic c).indicator exp) (exp c) := by
    refine ⟨(integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_Iic c), ?_⟩
    rw [integral_indicator measurableSet_Iic, integral_exp_Iic]
  rw [show t⁻¹ * k ^ 2 = k * exp c by rw [hc]; ring]
  refine (h.scale k).congr fun s => ?_
  have hs : t ≤ k / exp s ↔ s ≤ c := by
    rw [le_div_iff₀ (exp_pos s), ← le_div_iff₀' ht, ← hc, exp_le_exp]
  rw [tail, eq, indicator]
  simp only [mem_Iic, hs, Square.radius, exp_neg]
  split
  · field_simp
  · simp

private theorem massTail {t : ℝ} (ht : 0 < t) :
    Massing slice (b.tail t) (area * (t⁻¹ * b.factor)) := by
  have h : Massing rays (fun p => b.tail t (coord p) / Square.radius p ^ 2)
      (t⁻¹ * b.factor) := by
    apply (b.factor_ok.1.scale _).fiber
    · exact ((b.tail_meas t).comp continuous_coord.measurable).div
        (continuous_radius.measurable.pow_const _)
    · exact fun p => div_nonneg (b.tail_nonneg ht.le _) (sq_nonneg _)
    · exact Eventually.of_forall (b.rayTail ht)
  refine ⟨(integrable_slice_iff (b.tail_meas t)).mpr h.integrable, ?_⟩
  rw [integral_slice (b.tail_meas t), h.value]

def broad := b.tail b.lo
def tight (z : ℂ) := b.broad z - b.tail b.hi z

@[fun_prop] lemma broad_meas : Measurable b.broad := b.tail_meas _
@[fun_prop] lemma tight_meas : Measurable b.tight := b.broad_meas.sub (b.tail_meas _)

lemma broad_nonneg (z : ℂ) : 0 ≤ b.broad z := b.tail_nonneg b.lo_pos.le _

lemma lo_hi : b.lo ≤ b.hi := b.lo_lt.le.trans (b.a_lt.le.trans b.hi_gt.le)
lemma hi_pos : 0 < b.hi := b.lo_pos.trans_le b.lo_hi

lemma tight_nonneg (z : ℂ) : 0 ≤ b.tight z := by
  rw [tight, tail]
  split
  · rename_i h
    rw [broad, tail, ite_eq_left (b.lo_hi.trans h), sub_self]
  · rw [sub_zero]; exact b.broad_nonneg _

lemma tight_eq {z : ℂ} (hl : b.lo ≤ b.u z) (hh : b.u z < b.hi) :
    b.tight z = b.u z := by
  rw [tight, broad, tail, tail, ite_eq_left hl, ite_eq_right hh.not_ge, sub_zero]

lemma integrable_broad : Integrable b.broad slice := (b.massTail b.lo_pos).integrable

lemma integrable_tight : Integrable b.tight slice :=
  b.integrable_broad.sub (b.massTail b.hi_pos).integrable

lemma integral_broad : (∫ z, b.broad z ∂slice) ≤ 4 * area / b.a := by
  rw [broad, (b.massTail b.lo_pos).value, mul_comm 4 _, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ area_pos.le
  rw [← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right b.factor_ok.2 b.lo_pos.le).trans
    ((div_le_div_iff₀ b.lo_pos b.a_pos).mpr (by simpa using b.lo_bound))

lemma integral_tight : (∫ z, b.tight z ∂slice) ≤ 112 * area * b.w / b.a := by
  unfold tight broad
  rw [((b.massTail b.lo_pos).sub (b.massTail b.hi_pos)).value, ← mul_sub, ← sub_mul,
    inv_sub_inv b.lo_pos.ne' b.hi_pos.ne', b.span]
  have ha := b.a_pos
  have hw := b.w_pos
  have he := area_pos
  have hl : b.a / 4 ≤ b.lo := by rw [div_le_iff₀' (by norm_num)]; exact b.lo_bound
  calc
    _ ≤ area * (7 * b.a * b.w / (b.a / 4 * (b.a / 4)) * 1) := by
      have hp := b.lo_pos
      have hf := b.factor_ok.1.positive (fun _ => sq_nonneg _)
      gcongr
      · exact hl.trans b.lo_hi
      · exact b.factor_ok.2
    _ = _ := by field_simp; ring

lemma tight_pulse_pos {z : ℂ} (h : 0 < b.pulse z) : b.tight z = D z := by
  obtain ⟨ha,hc⟩ := (b.pulse_pos_iff.mp h).1
  rw [b.radius h]
  exact b.tight_eq (b.lo_lt.trans ha).le (hc.trans b.hi_gt)

lemma pulse_le_tight (z : ℂ) : b.pulse z ≤ b.tight z := by
  by_cases h : 0 < b.pulse z
  · rw [b.tight_pulse_pos h]
    exact b.pulse_le _
  · exact (not_lt.mp h).trans (b.tight_nonneg _)

lemma integrable_pulse : Integrable b.pulse slice := by
  refine b.integrable_tight.mono' b.measurable_pulse.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (b.pulse_nonneg z)]
  exact b.pulse_le_tight _

lemma integrable_sq : Integrable (fun z => b.pulse z ^ 2) slice := by
  refine (b.integrable_pulse.const_mul (2 * b.a)).mono'
    (b.measurable_pulse.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (b.pulse_le_two z) (b.pulse_nonneg z)

/-- Mean pulse cost coefficient. -/
def charge := ∫ z, b.pulse z ∂slice

lemma charge_nonneg : 0 ≤ b.charge := integral_nonneg b.pulse_nonneg

lemma charge_le : b.charge ≤ 112 * area * b.w / b.a :=
  (integral_mono b.integrable_pulse b.integrable_tight b.pulse_le_tight).trans b.integral_tight

/-- Squared speed. -/
def power := ∫ z, b.pulse z ^ 2 ∂slice

lemma power_nonneg : 0 ≤ b.power := integral_nonneg fun _ => sq_nonneg _

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade
