module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.FiniteCase
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame.Cost

/-!
# Negligible auxiliary parameters
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace AuxiliaryRecurrence

open Analysis.Langlands

open Filter _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

variable {I : Type} {U : UFrame I} (s : Frame U)

lemma num (n : ℕ) [n.AtLeastTwo] : Moderate s.M (OfNat.ofNat n) :=
  (limited_ofNat n).moderate

lemma dneg : Negligible s.M s.d := by
  rw [s.m_huge.negligible_iff]
  intro n
  have m := huge_iff.mp s.m_huge (100^(n+1) * (n+1).factorial)
  push_cast at m
  unfold Frame.d Frame.M at *
  ultra [m] with i mi
  have p : 0 < (s i).M := lt_of_le_of_lt (by positivity) mi
  rw [abs_of_pos (s i).d_pos,Scale.d,neg_div,Real.exp_neg]
  rw [← one_div, ← one_div (_^n)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) (n+1))
  have : 0 < (n+1).factorial := Nat.factorial_pos _
  rw [div_pow,le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
    mul_comm _ (100 ^ (n+1) : ℝ), pow_succ (s i).M]
  exact mul_le_mul_of_nonneg_left mi.le (by positivity)

lemma cast_small {s : Frame U} {x y : U.H ℝ} (h : Negligible s.M x) (e : y = x) :
    Negligible s.M y := e.symm ▸ h

lemma small_width : Negligible s.M (U.cls fun i => width (s i)) := by
  refine cast_small ((num s 504).mul_negligible (dneg s)) ?_
  unfold Frame.d
  ultra with i
  rfl

variable {s} {R : I → ℝ} (hr : Moderate s.M (U.cls R))
include hr

lemma small_err : Negligible s.M (U.cls fun i => err (s i) (R i)) := by
  refine cast_small (((num s 300).mul (hr.pow 5)).mul_negligible (dneg s)) ?_
  unfold Frame.d
  ultra with i
  rfl

lemma small_fee : Negligible s.M (U.cls fun i => fee (s i) (R i)) := by
  refine cast_small (((((num s 7).mul_negligible ((num s 4).mul_negligible (dneg s))).mul_moderate
    ((num s 2).mul hr)).mul_moderate hr).add (small_err hr)) ?_
  unfold Frame.d
  ultra with i
  rfl

lemma small_slip (p : 0 ≤ U.cls R) : Negligible s.M (U.cls fun i => slip (s i) (R i)) := by
  have root : Negligible s.M (U.cls fun i => Real.sqrt (err (s i) (R i))) := by
    apply CostLE.negligible
    · apply CostLE.of_sq _ le_rfl
      rw [zero_pow (by decide : 2 ≠ 0)]
      apply CostLE.zero
      refine cast_small (small_err hr) ?_
      ultra [p] with i hi
      rw [Real.sq_sqrt (err_nonneg _ hi)]
    · ultra with i; positivity
  refine cast_small
    ((moderate_one.add ((num s 100).mul (dneg s).moderate)).mul_negligible root) ?_
  unfold Frame.d
  ultra with i
  rfl

lemma enough {d : Side} {P : I → Finset Nat.Primes}
    (h : ∀ᶠ i in U.f, (s i).P d ≤ R i * (P i).card) :
    ∀ᶠ i in U.f, 20 * (s i).M * (s i).d * (s i).P d ≤ (P i).card := by
  have small := (((num s 20).mul moderate_self).mul_negligible (dneg s)).mul_moderate hr
  have small' := le_trans (le_abs_self _) (s.m_huge.negligible_iff.mp small 0)
  rw [pow_zero,inv_one] at small'
  unfold Frame.M Frame.d at small'

  ultra [h, small', s.large] with i hi si li
  have p := li.pos
  have d := (s i).d_pos
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) si

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
