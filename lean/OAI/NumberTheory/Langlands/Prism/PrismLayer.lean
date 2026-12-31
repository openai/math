module

public import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Layer integral via distance squeeze

Quantitative estimate towards P1 calculus:loss. In a fixed scalar window
`[a,b]`, define the level increment as the length of intersection of
each level's strip with the reference z. Compare it with gap drops
from the lower scalar to z, for the ray at time s (shifted back by
`s*t` at level t), using sandwich bounds. Inserting a delay/shift of
a or b to align respectively the lower or upper endpoint score
gives lower and upper estimates. Integrating converts these
to a squeeze by distance-square differences, the two bounds
differing by an explicit constant over s.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open MeasureTheory Set

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

private def kernel (x y : X) (s t : ℝ) : ℝ :=
  if t ≤ 0 then gap y (shift x (-(s*t))) else gap (shift x (-(s*t))) y

private lemma kernel_integral (x y : X) {s : ℝ} (hs : 0 < s) :
    Integrable (kernel x y s) ∧
    ∫ t, kernel x y s t = d₂ x y ^ 2 / (2*s) := by
  let f (x y : X) (t : ℝ) := gap x (shift y (s*t))
  let p := (Ioi 0).indicator (f x y)
  let n := (Ici 0).indicator (f y x)
  have h (x y : X) : IntegrableOn (f x y) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t => gap x (shift y t)) 0 hs).mpr
      (integrableOn_gap_shift ..)
  have hp : Integrable p := (integrable_indicator_iff measurableSet_Ioi).mpr (h _ _)
  have hi : Integrable n := (integrable_indicator_iff measurableSet_Ici).mpr
    (by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact h _ _)
  have hn : Integrable (fun t => n (-t)) :=
    (Measure.measurePreserving_neg _).integrable_comp_of_integrable hi
  rw [show kernel x y s = (fun t => p t + n (-t)) by
    ext t
    simp only [kernel,p,n,indicator,mem_Ioi,mem_Ici,neg_nonneg,f]
    rcases lt_or_ge 0 t with h|h
    · simp [h,h.not_ge,gap_shift_left]
    · simp [h,h.not_gt]]
  refine ⟨hp.add hn, ?_⟩
  rw [integral_add hp hn, integral_neg_eq_self, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, d₂_sq,
    mul_comm 2, div_mul_eq_div_div, add_div _ _ s, sqGap_div x y hs, sqGap_div y x hs]
  unfold f
  ring

private lemma kernel_sub (x : X) {y z : X} (h : y ≤ z) (s t : ℝ) :
    kernel x y s t - kernel x z s t =
      rk ((shift x (-(s*t)) ⊔ y) ⊓ z) - rk y - (if t ≤ 0 then rk z - rk y else 0) := by
  unfold kernel
  rw [← gap_drop _ h]
  split
  · rw [gap_eq y, gap_eq z, gap_eq, gap_eq, sup_comm y, sup_comm z]
    ring
  · rw [sub_zero]

private lemma shifted (x y z : X) (c : ℝ) {s} (hs : 0 < s) :
    (∫ t, (kernel (shift x c) y s t - kernel (shift x c) z s t)) =
      (d₂ x y ^ 2 - d₂ x z ^ 2 + 2 * c * (rk z - rk y)) / (2*s) := by
  rw [integral_sub (kernel_integral _ _ hs).1 (kernel_integral _ _ hs).1,
    (kernel_integral _ _ hs).2, (kernel_integral _ _ hs).2,
    d₂_shift_left_sq, d₂_shift_left_sq]
  ring

variable {L : Type*} [CompleteLattice L] [Ranked L] {o : X}

def intake (R : Prism L o) (z : X) (a b : ℝ) (u : L) : ℝ :=
  rk (R.strip a b u ⊓ z) - rk (shift o a)

def intakeLayer (R : Prism L o) (z : X) (a b : ℝ) (F : Score L) (t : ℝ) : ℝ :=
  R.intake z a b (F.ge t) - if t ≤ 0 then rk z - rk (shift o a) else 0


variable {R : Prism L o} {F : Score L} {a b s : ℝ} {x z : X}

omit [Ranked L] in
private lemma level (c t : ℝ) (hs : 0 < s) :
    (((F.scale s).addConst c).addConst (-(s*t))).ge c = F.ge t := by
  rw [Score.ge_addConst, Score.ge_addConst,
    show c - -(s*t) - c = s*t by ring, ge_scale_pos _ hs]
  congr 1
  exact mul_div_cancel_left₀ _ hs.ne'

theorem Sends.layer_bounds [RankCC X]
    (hs : 0 < s) (hx : R.Sends (F.scale s) x)
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    let g := R.intakeLayer z a b F
    let D := (d₂ x (shift o a)^2 - d₂ x z ^ 2)
    Integrable g ∧
    (D + 2*a*(rk z - rk (shift o a))) / (2*s) ≤ (∫ t, g t) ∧
    (∫ t, g t) ≤ (D + 2*b*(rk z - rk (shift o a))) / (2*s) := by
  intro g D
  let f c t := kernel (shift x c) (shift o a) s t - kernel (shift x c) z s t
  have lo (t : ℝ) : f a t ≤ g t := by
    have ht := ((hx.addConst a).addConst (-(s*t))).clip_le hab
    have k : (shift (shift x a) (-(s*t)) ⊔ shift o a) ⊓ shift o b ≤ R.strip a b (F.ge t) :=
      ht.trans (R.strip_mono _ _ ((Score.gt_le_ge _ _).trans (level _ _ hs).le))
    have j := (inf_le_inf le_rfl hb).trans k
    unfold f g intakeLayer intake
    rw [kernel_sub _ ha]
    gcongr
    exact rk_mono (le_inf j inf_le_right)
  have hi (t : ℝ) : g t ≤ f b t := by
    have ht := ((hx.addConst b).addConst (-(s*t))).strip_le a b
    rw [level _ _ hs] at ht
    unfold f g intakeLayer intake
    rw [kernel_sub _ ha]
    gcongr
    exact rk_mono (inf_le_inf ht le_rfl)
  have int c : Integrable (f c) :=
    (kernel_integral _ _ hs).1.sub (kernel_integral _ _ hs).1
  have ig : Integrable g := by
    have hm : Antitone (fun t => R.intake z a b (F.ge t)) := by
      intro u v h
      exact sub_le_sub (rk_mono (inf_le_inf (R.strip_mono _ _ (F.ge_antitone h)) le_rfl)) le_rfl
    apply integrable_of_le_of_le _ (.of_forall lo) (.of_forall hi) (int _) (int _)
    exact (hm.measurable.sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable
  exact ⟨ig, (shifted _ _ _ _ hs).ge.trans (integral_mono (int a) ig lo),
    (integral_mono ig (int b) hi).trans (shifted _ _ _ _ hs).le⟩

def flux (R : Prism L o) (F : Score L) (z : X) (s : ℝ) :=
  (s ^ 2 * F.d2 0 ^ 2 - d₂ (R.send (F.scale s)) z ^ 2) / (2 * s)

/-- The ray is defined and has the expected speed. -/
structure HasRay (R : Prism L o) (F : Score L) : Prop where
  sends : ∀ s, 0 < s → R.Sends (F.scale s) (R.send (F.scale s))
  speed : ∀ s, 0 < s → d₂ (R.send (F.scale s)) o = s * F.d2 0
  rk : ∀ s, 0 < s → Ranked.rk (R.send (F.scale s)) = Ranked.rk o + s * F.mean

open _root_.Filter Topology

variable [RankCC X]

theorem HasRay.integrable (h : R.HasRay F)
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    Integrable (R.intakeLayer z a b F) :=
  ((h.sends _ one_pos).layer_bounds one_pos hab ha hb).1

theorem HasRay.layer_lim (h : R.HasRay F)
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    Tendsto (R.flux F z) atTop (𝓝 (a * F.mean + ∫ t, R.intakeLayer z a b F t)) := by
  let p := a * F.mean
  let E (c : ℝ) := (BT.mass X * a ^ 2 + 2*c*(Ranked.rk z - Ranked.rk (shift o a))) / 2
  suffices Tendsto (fun s => R.flux F z s - p) atTop (𝓝 (∫ t, R.intakeLayer z a b F t)) by
    simpa using this.const_add p
  have id (c s : ℝ) (hs : 0 < s) :
      let x := R.send (F.scale s)
      (d₂ x (shift o a)^2 - d₂ x z ^ 2 + 2*c*(Ranked.rk z - Ranked.rk (shift o a))) / (2*s)
        = R.flux F z s - p + E c / s := by
    dsimp only [flux, p, E]
    rw [d₂_shift_right_sq, h.speed s hs, h.rk s hs]
    field_simp
    ring
  have lim (c w : ℝ) : Tendsto (fun s => w - E c / s) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub (tendsto_const_nhds.div_atTop
      (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop) (a := E c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim b _) (lim a _) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [sub_le_iff_le_add, ← id b s hs]
    exact ((h.sends _ hs).layer_bounds hs hab ha hb).2.2
  · filter_upwards [eventually_gt_atTop 0] with s hs
    rw [le_sub_iff_add_le, ← id a s hs]
    exact ((h.sends _ hs).layer_bounds hs hab ha hb).2.1

theorem HasRay.layer (h : R.HasRay F)
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    R.J F z = a * F.mean + ∫ t, R.intakeLayer z a b F t :=
  (h.layer_lim hab ha hb).limUnder_eq

end OAI.NumberTheory.Langlands.Prism

/-!
# Charge by level intake; angle excess

P1 calculus:loss and calculus:angle.
-/
namespace OAI.NumberTheory.Langlands.Prism

open MeasureTheory Set

variable {L X : Type*} [CompleteLattice L] [Ranked L]
  [Lattice X] [Ranked X] [BT X] {o : X}
  {a b : ℝ} {z : X} (R : Prism L o)

lemma intake_top (hab : a ≤ b) (hb : z ≤ shift o b) :
    R.intake z a b ⊤ = rk z - rk (shift o a) := by
  rw [intake, strip_top _ hab, inf_eq_right.mpr hb]

lemma intake_bot [CutOK L] (ha : shift o a ≤ z) (b : ℝ) :
    R.intake z a b ⊥ = 0 := by
  rw [intake, strip_bot, inf_eq_left.mpr ha, sub_self]

/-- Window formula on indicators. -/
def fee (z : X) (a b : ℝ) (u : L) : ℝ :=
  a * rk u + R.intake z a b u

lemma fee_evaluate (z : X) (a b : ℝ) (u : L) :
    R.fee z a b u =
      a * rk u + rk (R.strip a b u ⊓ z) - rk (shift o a) :=
  (add_sub_assoc ..).symm

lemma fee_top (hab : a ≤ b) (hb : z ≤ shift o b) :
    R.fee z a b ⊤ = rk z - rk o := by
  rw [fee, intake_top _ hab hb, rk_shift, R.mass]
  ring

lemma fee_bot [CutOK L] (ha : shift o a ≤ z) (b : ℝ) :
    R.fee z a b ⊥ = 0 := by
  rw [fee, rk_bot, mul_zero, intake_bot _ ha, add_zero]

section

variable [CutOK L] [RankCC X] {R} {F : Score L}

theorem HasRay.by_layer (h : R.HasRay F) (hf : F.L1)
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    let f t := R.fee z a b (F.ge t) - if t ≤ 0 then R.fee z a b ⊤ else 0
    Integrable f ∧ R.J F z = ∫ t, f t := by
  let g t := Ranked.rk (F.ge t) - if t ≤ 0 then Ranked.rk (⊤ : L) else 0
  intro f
  obtain ⟨ig,eg⟩ : Integrable g ∧ F.mean = _ := Score.mean_by_layer hf
  have i := h.integrable hab ha hb
  have e : f = (fun t => a * g t + R.intakeLayer z a b F t) := by
    ext t
    dsimp [f,g,intakeLayer,fee]
    rw [intake_top _ hab hb]
    split <;> ring
  rw [e]
  refine ⟨(ig.const_mul a).add i, ?_⟩
  rw [h.layer hab ha hb, eg, integral_add (ig.const_mul a) i, integral_const_mul]

theorem HasRay.fee_eq {u : L} (h : R.HasRay (.ind u))
    (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) :
    R.J (.ind u) z = R.fee z a b u := by
  rw [(h.by_layer (Score.bounded_ind u).l2.l1 hab ha hb).2]
  have e (t : ℝ) :
      R.fee z a b ((Score.ind u).ge t) - (if t ≤ 0 then R.fee z a b ⊤ else 0) =
        (Ioc 0 1).indicator (fun _ => R.fee z a b u) t := by
    rw [Score.ge_ind]
    rcases lt_or_ge 0 t with k|k
    · rcases le_or_gt t 1 with i|i
      · simp [k.not_ge, i, indicator, k]
      · simp [k.not_ge, i.not_ge, indicator, k, fee_bot _ ha]
    · simp [k,indicator,k.not_gt]
  simp_rw [e, integral_indicator measurableSet_Ioc]
  simp

end

omit [BT X] in
private lemma cut_diff {x y : X} (h : x ≤ y) (z : X) :
    rk (y ⊓ z) - rk (x ⊓ z) ≤ rk y - rk x := by
  linarith only [rk_sup_add_rk_inf x z, rk_sup_add_rk_inf y z,
    rk_mono (sup_le_sup h (le_refl z))]

omit [BT X] [Ranked L] in
private lemma angle_aux (s : L → X) (m : Monotone s) (z : X) (u v : L) :
    rk (s u ⊓ z) + rk (s v ⊓ z) - rk (s (u ⊔ v) ⊓ z) - rk (s (u ⊓ v) ⊓ z) ≤
      rk (s u ⊓ s v) - rk (s (u ⊓ v)) := by
  have hd := cut_diff (show s (u ⊓ v) ≤ s u ⊓ s v from
    le_inf (m inf_le_left) (m inf_le_right)) z
  have hi : (s u ⊓ z) ⊔ (s v ⊓ z) ≤ s (u ⊔ v) ⊓ z :=
    sup_le (inf_le_inf (m le_sup_left) le_rfl) (inf_le_inf (m le_sup_right) le_rfl)
  have hm := rk_sup_add_rk_inf (s u ⊓ z) (s v ⊓ z)
  rw [inf_inf_inf_comm, inf_idem] at hm
  linarith only [hm,hd,rk_mono hi]

theorem fee_angle_le (z : X) (a b : ℝ) (u v : L) :
    R.fee z a b u + R.fee z a b v - R.fee z a b (u ⊔ v) - R.fee z a b (u ⊓ v) ≤
      rk (R.strip a b u ⊓ R.strip a b v) - rk (R.strip a b (u ⊓ v)) := by
  simp only [fee_evaluate]
  have h := angle_aux _ (R.strip_mono a b) z u v
  linarith only [h, congrArg (a * ·) (rk_sup_add_rk_inf u v)]

theorem fee_angle_eq (a b : ℝ) (u v : L) :
    let z := R.strip a b u ⊓ R.strip a b v
    R.fee z a b u + R.fee z a b v - R.fee z a b (u ⊔ v) - R.fee z a b (u ⊓ v) =
      rk z - rk (R.strip a b (u ⊓ v)) := by
  intro z
  have hu : z ≤ R.strip a b u := inf_le_left
  have hv : z ≤ R.strip a b v := inf_le_right
  have hs : z ≤ R.strip a b (u ⊔ v) := hu.trans (R.strip_mono _ _ le_sup_left)
  have hi : R.strip a b (u ⊓ v) ≤ z :=
    le_inf (R.strip_mono _ _ inf_le_left) (R.strip_mono _ _ inf_le_right)
  simp only [fee_evaluate, inf_eq_right.mpr hu, inf_eq_right.mpr hv,
    inf_eq_right.mpr hs, inf_eq_left.mpr hi]
  linarith only [congrArg (a * ·) (rk_sup_add_rk_inf u v)]

lemma intake_diff_le (z : X) (hab : a ≤ b) (u v : L) :
    R.intake z a b u - R.intake z a b v ≤ (b-a) * gap u v := by
  rw [intake, intake, sub_sub_sub_cancel_right, gap_eq]
  calc
    _ ≤ rk (R.strip a b (u ⊔ v) ⊓ z) - rk (R.strip a b v ⊓ z) :=
      sub_le_sub (rk_mono (inf_le_inf (R.strip_mono _ _ le_sup_left) le_rfl)) le_rfl
    _ ≤ _ := (cut_diff (R.strip_mono _ _ le_sup_right) z).trans (by
      rw [R.rk_strip hab, R.rk_strip hab]; exact (by ring_nf; exact le_rfl))

lemma fee_mono_bounds (z : X) (hab : a ≤ b) {u v : L} (h : u ≤ v) :
    a * (rk v - rk u) ≤ R.fee z a b v - R.fee z a b u ∧
    R.fee z a b v - R.fee z a b u ≤ b * (rk v - rk u) := by
  rw [fee,fee]
  have l := R.intake_diff_le z hab u v
  have r := R.intake_diff_le z hab v u
  rw [gap_eq_zero.mpr h,mul_zero] at l
  rw [gap_eq,sup_eq_left.mpr h] at r
  constructor <;> linarith only [l,r]

lemma continuous_fee [MetricSpace L] [RankMetric L] (z : X) (hab : a ≤ b) :
    Continuous (R.fee z a b) := by
  refine (continuous_const.mul continuous_rk).add ?_
  let c : NNReal := ⟨b-a, sub_nonneg.mpr hab⟩
  have e (u v : L) : R.intake z a b u - R.intake z a b v ≤ c * dist u v := by
    rw [dist_eq_rdist]
    exact (R.intake_diff_le z hab u v).trans (mul_le_mul_of_nonneg_left (gap_le_rdist ..) c.2)
  refine (show LipschitzWith c (R.intake z a b) from LipschitzWith.of_dist_le_mul ?_).continuous
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨e _ _, by rw [dist_comm]; exact e _ _⟩

variable [CutOK L] {F : Score L}

lemma hasRay_of_sends [RankCC X]
    (h : ∀ s, 0 < s → R.Sends (F.scale s) (R.send (F.scale s))) :
    R.HasRay F where
  sends := h
  speed s hs := by
    rw [(h s hs).d₂_base, ← Score.d2_scale F 0 hs.le, Score.zero_scale]
  rk s hs := by
    rw [add_comm, ← sub_eq_iff_eq_add, (h s hs).rk_sub, Score.mean_scale _ hs.le]

lemma hasRay_bounded [RankCC X] (hf : F.Bounded) : R.HasRay F :=
  R.hasRay_of_sends (fun s _ => R.sends_bounded (hf.scale s))

lemma J_ind [RankCC X] (hab : a ≤ b) (ha : shift o a ≤ z) (hb : z ≤ shift o b) (u : L) :
    R.J (.ind u) z = R.fee z a b u :=
  (R.hasRay_bounded (Score.bounded_ind _)).fee_eq hab ha hb

lemma hasRay [MetricSpace X] [BTMetric X] [CompleteSpace X] (hf : F.L2) :
    R.HasRay F := by
  have := BTMetric.rankCC X
  exact R.hasRay_of_sends (fun s _ => R.sends (hf.scale s))

end OAI.NumberTheory.Langlands.Prism
