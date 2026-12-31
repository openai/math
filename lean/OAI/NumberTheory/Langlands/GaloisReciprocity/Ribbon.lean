module

import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Ribbon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Law
public import OAI.Analysis.Langlands.Energy.MeshBudget

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Uniform band energy and flatness on ribbons

Use a deck view (regular or checked) in which the slot is a union of
rectangular stamps. Consistent normalization for winding estimates as
well as mesh energy estimates.
-/

open Tiles ArithmeticIntersections Real Rim Analysis.Langlands.Energy

namespace Tiles.Band.Good

variable {b : Band}

def stamp (h : b.Good) (s : Side) : FBand (1/10) :=
  match s with
  | .low => ⟨b.t, b.t + b.w, lt_add_of_pos_right _ h.wp,
      by simpa using h.ws⟩
  | .high => ⟨-(b.t + b.w), -b.t, neg_lt_neg (lt_add_of_pos_right _ h.wp),
      by linarith [h.ws]⟩

@[simp] theorem stamp_len (h : b.Good) (s : Side) : (h.stamp s).len = b.w := by
  cases s <;> simp only [FBand.len, stamp] <;> ring

theorem w_one (h : b.Good) : b.w ≤ 1 := h.ws.trans (by norm_num)

theorem one_log (h : b.Good) : 1 ≤ log (2 / b.w) :=
  (le_log_iff_exp_le (div_pos (by norm_num) h.wp)).mpr
    (exp_one_lt_three.le.trans ((le_div_iff₀ h.wp).mpr (by linarith [h.ws])))

end Tiles.Band.Good

namespace Angular.Ribbon

open Analysis.Langlands

variable {K : Sky} (r : Ribbon K) {b : Band}

def depth (b : Band) : ℝ := r.D.factor * b.m / b.w

theorem depth_pos (h : b.Good) : 0 < r.depth b :=
  div_pos (mul_pos r.D.pos h.mp) h.wp

def peak (s : Side) (b : Band) : ℝ := exp (Band.coeff s * b.t) * r.depth b

theorem peak_pos (h : b.Good) (s : Side) : 0 < r.peak s b :=
  mul_pos (exp_pos _) (r.depth_pos h)

theorem peak_le (h : b.Good) (s : Side) :
    exp b.t * (r.peak s b)^2 * b.w ≤ 4 * (b.vol s / b.w) := by
  calc
    _ = r.D.factor^2 * (b.vol s / b.w) := by
      cases s <;> simp only [peak, depth, Band.vol, Band.coeff, Band.other, zero_mul,
        neg_mul, one_mul, exp_neg, exp_zero] <;> field_simp [h.wp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by nlinarith [r.D.pos, r.D.le]) (div_pos (h.vol_pos s) h.wp).le

theorem depth_le (h : b.Good) (s : Side) :
    (h.stamp s).lower * (r.depth b)^2 * b.w ≤ 4 * (b.vol s / b.w) := by
  apply le_trans _ (r.peak_le h s)
  rw [peak, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.wp.le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [pow_two, ← exp_add, ← exp_add, FBand.lower, exp_le_exp]
  cases s <;> simp only [Band.Good.stamp, Band.coeff] <;> linarith [h.wp]

theorem thick_zero (s : Side) {z : K.Z} (hz : z ∉ r.support b) :
    (r.slot s b).thick z = 0 :=
  by_contra fun h => hz (r.mem_support h)

theorem gauge_band (h : b.Good) (s : Side) :
    InBand b.t b.w (r.peak s b) (r.slot s b).thick := by
  refine ⟨fun z => ?_, fun z hz => ⟨(r.mem_support hz).1.1.le, (r.mem_support hz).1.2⟩⟩
  by_cases hz : z ∈ r.support b
  · rw [r.thick_of_mem h s hz]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz.1.1.le
        (by cases s <;> norm_num [Band.coeff]))) (r.depth_pos h).le
  · rw [r.thick_zero s hz]
    exact (r.peak_pos h s).le

theorem piece (h : b.Good) (s : Side) {α : Type*} {f : K.Z → α}
    (hf : ∀ z w, f z = f w → (z.2 ∈ r.carrier ↔ w.2 ∈ r.carrier)) :
    Energy.Piece f ∅ b.t b.w (r.peak s b) (r.slot s b).thick := by
  refine ⟨r.gauge_band h s, fun z w he hz hw hend _ => ?_⟩
  by_cases hg : z.2 ∈ r.carrier
  · rw [r.thick_of_mem h s ⟨⟨hz, hw.trans hend.le⟩, hg⟩,
      r.thick_of_mem h s ⟨⟨hz.trans_le hw, hend.le⟩, (hf _ _ he).mp hg⟩]
    cases s with
    | low => left; simp [Band.coeff]
    | high =>
      right
      simp only [Band.coeff, neg_mul, one_mul, exp_neg]
      field_simp
  · left
    exact (r.thick_zero s (fun hz => hg hz.2)).trans
      (r.thick_zero s (fun hw => hg ((hf _ _ he).mpr hw.2))).symm

theorem energy (h : b.Good) (s : Side) {α : Type*} {f : K.Z → α} {L C : ℝ}
    (hf : ∀ z w, f z = f w → (z.2 ∈ r.carrier ↔ w.2 ∈ r.carrier))
    (hm : MeshBudget K.energy f L C) :
    (r.slot s b).Regular ∧
    (r.slot s b).energy ≤ 4 * C * (L + log (2 / b.w)) * (b.vol s / b.w) := by
  have hp := r.piece h s hf
  have hlo : exp (-log (2 / b.w)) ≤ b.w := by
    rw [exp_neg, exp_log (div_pos (by norm_num) h.wp), inv_div]
    linarith [h.wp]
  refine ⟨⟨hm.jordan hp h.w_one, hm.finite hp h.w_one⟩,
    (hm.pay_one (r.peak_pos h s).le hp h.w_one h.one_log (by simp; positivity) hlo).trans ?_⟩
  have hn := mul_nonneg hm.C_nonneg
    (add_nonneg hm.L_nonneg (zero_le_one.trans h.one_log))
  calc
    _ = C * (L + log (2 / b.w)) * (exp b.t * r.peak s b ^ 2 * b.w) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (r.peak_le h s) hn).trans_eq (by ring)

open _root_.MeasureTheory TimeGroup

private theorem ae_time_ne (K : Sky) (x : ℝ) :
    ∀ᵐ z ∂K.κ, z.1.toAdd ≠ x := by
  rw [ae_iff]
  simpa only [band, add_zero, Set.Icc_self, Set.mem_singleton_iff,
    not_not, ENNReal.ofReal_zero] using kappa_band K.G x 0

theorem flat (h : b.Good) (s : Side)
    {H : GField} (proj : K.G →ₜ* H.G) (C : Set H.G)
    (hc : ∀ z : K.Z, z.2 ∈ r.carrier ↔ label s proj z ∈ C) :
    Flat (r.slot s b) s proj C (h.stamp s) (r.depth b) := by
  unfold Flat
  cases s with
  | low =>
    exact Filter.Eventually.of_forall fun z => by
      have he : TimeGroup.map proj z ∈ rect b.t (b.t+b.w) C ↔ z ∈ r.support b :=
        and_congr_right (fun _ => (hc z).symm)
      change (r.slot .low b).thick z =
        Profile.colored b.t (b.t+b.w) C (r.depth b) (TimeGroup.map proj z)
      by_cases hz : z ∈ r.support b
      · rw [r.thick_of_mem h _ hz, Profile.colored, Profile.bar_mem _ _ (he.mpr hz),
          max_eq_left (r.depth_pos h).le]
        simp [Band.coeff, depth]
      · rw [r.thick_zero _ hz, Profile.colored, Profile.bar_notMem _ _ (he.not.mpr hz)]
  | high =>
    filter_upwards [ae_time_ne K (-(b.t+b.w)), ae_time_ne K (-b.t)] with z hx hy
    have he : TimeGroup.map proj z ∈ rect (-(b.t+b.w)) (-b.t) C ↔ z⁻¹ ∈ r.support b := by
      rw [r.mem_support_iff, hc]
      change ((-(b.t+b.w) < z.1.toAdd ∧ z.1.toAdd ≤ -b.t) ∧ proj z.2 ∈ C) ↔
        ((b.t < -z.1.toAdd ∧ -z.1.toAdd ≤ b.t+b.w) ∧ (proj z.2⁻¹)⁻¹ ∈ C)
      rw [map_inv, inv_inv]
      refine and_congr_left (fun _ => ?_)
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith [h₂.lt_of_ne hy], by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hx), by linarith⟩
    change (r.slot .high b).thick.adjoint z =
      Profile.colored (-(b.t+b.w)) (-b.t) C (r.depth b) (TimeGroup.map proj z)
    rw [Profile.adjoint_apply, Profile.colored]
    by_cases hz : z⁻¹ ∈ r.support b
    · rw [r.thick_of_mem h _ hz, Profile.bar_mem _ _ (he.mpr hz),
        max_eq_left (r.depth_pos h).le, ← mul_assoc, scale, ← exp_add]
      simp [Band.coeff, depth]
    · rw [r.thick_zero _ hz, mul_zero, Profile.bar_notMem _ _ (he.not.mpr hz)]

theorem budget_le (h : b.Good) (s : Side) {c q Q T : ℝ}
    (hc : 0 ≤ c) (hq : q ≤ Q) (hQ : 0 ≤ Q) (hT : 1 ≤ T) :
    budget (h.stamp s) (r.depth b) T⁻¹ q c ≤
      (4*c*(4+Q)) * (T/b.w)^2 * b.vol s := by
  have hw := h.wp
  have ht := zero_lt_one.trans_le hT
  have hv := h.vol_pos s
  have hl := zero_le_one.trans h.one_log
  have hs : (1+T⁻¹) * log (2/b.w) + q / T⁻¹ ≤ (4+Q) * (T^2/b.w) := by
    have ht2 : T ≤ T^2/b.w := (le_div_iff₀ hw).mpr
      (by rw [pow_two]; gcongr; exact h.w_one.trans hT)
    calc
      _ ≤ 2 * (2/b.w) + Q*T := by
        rw [div_inv_eq_mul]
        gcongr
        · linarith [inv_le_one_of_one_le₀ hT]
        · linarith [log_le_sub_one_of_pos (show 0 < 2/b.w by positivity)]
      _ ≤ _ := by
        rw [add_mul]
        apply add_le_add _ (mul_le_mul_of_nonneg_left ht2 hQ)
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) hw.le
  rw [budget, h.stamp_len, mul_assoc c, mul_assoc c, mul_assoc c]
  calc
    _ ≤ c * ((4*(b.vol s / b.w)) * ((4+Q) * (T^2/b.w))) := by
      have := (h.stamp s).lower_pos
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hs (by positivity)).trans
          (mul_le_mul_of_nonneg_right (r.depth_le h s) (by positivity))) hc
    _ = _ := by ring

theorem energy_sq (h : b.Good) (s : Side) {α : Type*} {f : K.Z → α} {L C : ℝ}
    (hf : ∀ z w, f z = f w → (z.2 ∈ r.carrier ↔ w.2 ∈ r.carrier))
    (hm : MeshBudget K.energy f L C) :
    (r.slot s b).Regular ∧
    (r.slot s b).energy ≤ (4*C*(L+2)) * b.w⁻¹^2 * b.vol s := by
  obtain ⟨hr,he⟩ := r.energy h s hf hm
  have hv := h.vol_pos s
  have hw := h.wp
  have hc := hm.C_nonneg
  refine ⟨hr, he.trans ?_⟩
  calc
    _ ≤ 4*C*((L+2)/b.w)*(b.vol s/b.w) := by
      rw [add_div L]
      gcongr
      · exact (le_div_iff₀ hw).mpr (mul_le_of_le_one_right hm.L_nonneg h.w_one)
      · exact (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
    _ = _ := by ring

end Angular.Ribbon
end OAI.NumberTheory.Langlands.GaloisReciprocity
