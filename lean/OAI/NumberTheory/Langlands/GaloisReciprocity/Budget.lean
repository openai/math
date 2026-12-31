module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections

/-!
# Energy on short format boxes

Polylogarithmic cost at every width. Unlike Pixel.Budget, independent
of externally chosen scales as the box is a plain rectangular slab.
-/

open Real

namespace Pitch

open Analysis.Langlands

lemma format_log (a : Arc) : 1 ≤ log (2 / a.len) :=
  (le_log_iff_exp_le (div_pos (by norm_num) a.len_pos)).mpr
    (exp_one_lt_three.le.trans ((le_div_iff₀ a.len_pos).mpr (by
      have h : a.len ≤ 1/2 := a.len_le.trans (by norm_num [bandwidth])
      linarith)))

lemma format_upper (a : Arc) : a.upper ≤ 2 * a.lower := by
  have h := add_one_le_exp (a.lo - a.hi)
  rw [exp_sub] at h
  have h' := a.short
  unfold bandwidth at h'
  have d : 1/2 ≤ a.lower / a.upper := le_trans (by linarith) h
  linarith [(le_div_iff₀ a.upper_pos).mp d]

lemma format_mass (b : Box) : b.mass * b.moment ≤ formatCost b := by
  rw [formatCost, mul_assoc b.mass, mul_assoc b.mass]
  apply mul_le_mul_of_nonneg_left _ b.mass_pos.le
  rw [mul_comm b.band.lower, Box.moment]
  apply (mul_le_mul_of_nonneg_left
    (show b.band.moment ≤ b.band.lower by unfold FBand.moment; linarith [format_upper b.band])
    b.pos.le).trans
  exact le_mul_of_one_le_right (mul_nonneg b.pos.le b.band.lower_pos.le) (format_log b.band)

private theorem format_len_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y)
    (hy : 1 ≤ log (2/y)) : x * log (2/x) ≤ y * log (2/y) := by
  have hpy := hx.trans_le h
  calc
    _ = x * (log (2/y) + log (y/x)) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
    _ ≤ x * (log (2/y) + (y/x-1)) :=
      mul_le_mul_of_nonneg_left (by gcongr; exact log_le_sub_one_of_pos (by positivity)) hx.le
    _ ≤ _ := by nlinarith [mul_div_cancel₀ y hx.ne']

lemma format_subbox {a b : Box} (h : a ≤ b) : formatCost a ≤ 2 * formatCost b := by
  have hm : a.band.len ≤ b.band.len := sub_le_sub h.1.2 h.1.1
  have hw : a.band.lower ≤ 2 * b.band.lower :=
    (exp_le_exp.mpr (a.band.lt.le.trans h.1.2)).trans (format_upper b.band)
  have E (a : Box) : formatCost a =
      a.age^2 * (a.band.len * log (2/a.band.len)) * a.band.lower := by
    rw [formatCost, Box.mass]; ring
  rw [E, E, mul_left_comm (2:ℝ)]
  exact mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ a.pos.le h.2 _)
      (format_len_mono a.band.len_pos hm (format_log b.band))
      (mul_nonneg a.band.len_pos.le (zero_le_one.trans (format_log _))) (sq_nonneg _))
    hw a.band.lower_pos.le (mul_nonneg (sq_nonneg _) (mul_nonneg b.band.len_pos.le
      (zero_le_one.trans (format_log _))))

lemma box_piece (K : Sky) (b : Box) :
    Energy.Piece (fun _ : K.Z => ()) ∅ b.band.lo b.band.len b.age b.profile := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z
    rw [b.profile_apply]
    split
    · exact le_rfl
    · exact b.pos.le
  · intro z hz
    rw [FBand.len, add_sub_cancel]
    rw [b.profile_apply] at hz
    split at hz
    · exact Set.Ioc_subset_Icc_self (by assumption)
    · contradiction
  · intro z w _ hlo hle hhi _
    rw [FBand.len, add_sub_cancel] at hhi
    left
    rw [b.profile_apply, b.profile_apply, ite_eq_left ⟨hlo, hle.trans hhi.le⟩,
      ite_eq_left ⟨hlo.trans_le hle, hhi.le⟩]

end Pitch

open FundamentalCurve Pitch

/-- Energy estimate uniform in short box parameters. -/
theorem StageBudget.format {B : Base} {T : Tower B} {C}
    (h : StageBudget (⊥ : LieQuotient T.K) C)
    (c : Backdrop T) (s : Side) (b : Pitch.Box) :
    (box c.sky s b).Regular ∧ (box c.sky s b).energy ≤ C * formatCost b := by
  have hm := h.const c
  have hw := b.band.len_le.trans (show bandwidth ≤ 1 by norm_num [bandwidth])
  have hp := box_piece c.sky b
  have hx := b.band.len_pos
  have hlo : exp (-log (2/b.band.len)) ≤ b.band.len := by
    rw [exp_neg, exp_log (by positivity), inv_div]
    linarith
  refine ⟨⟨hm.jordan hp hw, hm.finite hp hw⟩,
    (hm.pay_one b.pos.le hp hw (format_log _) (by simp; positivity) hlo).trans_eq ?_⟩
  rw [formatCost, Box.mass, FBand.lower]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity
