module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Comparing for shorter durations in `Return`
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac

section
variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
  [IsDense R] {E : R.Bundle}

private theorem align (U V : E.Cut) {a b : ℝ} (h : a ≤ b) :
    gap (s.sp a b E U) (s.sp a b E V) =
      gap (s.sp 0 (b-a) E U) (s.sp 0 (b-a) E V) := by
  have c (a b : ℝ) :
      Continuous (fun p : E.Cut × E.Cut => gap (s.sp a b E p.1) (s.sp a b E p.2)) :=
    continuous_gap.comp (((s.continuous_sp _ _ _).comp continuous_fst).prodMk
      ((s.continuous_sp _ _ _).comp continuous_snd))
  refine closure_minimal ?_ (isClosed_eq (c _ _) (c _ _)) ((E.dense.prod E.dense) (U,V))
  rintro ⟨X,Y⟩ ⟨hx,hy⟩
  simp only [Set.mem_ofPred_eq]
  change E.Rational X at hx
  change E.Rational Y at hy
  rw [s.gap_formula hx hy, s.gap_formula hx hy, width, width, sub_zero,
    v.deg_reduce_translate _ (add_neg_cancel a) (show b + -a = b-a by ring) h]

private theorem bound (U V : E.Cut) {a b : ℝ} (h : a < b) (ε : ℝ) :
    (1-ε) * v.len (s.sp a b E U).obj ≤
      v.len (s.sp a b E U ⊓ s.sp a b E V).obj ↔
      gap (s.sp 0 (b-a) E U) (s.sp 0 (b-a) E V) / (b-a) ≤ ε * v.weight * R.rank U.obj := by
  rw [← align s U V h.le, gap, rk_sb, rk_sb, Place.len, Place.len,
    ← mul_div_assoc, div_le_div_iff_of_pos_right v.weight_pos,
    div_le_iff₀ (sub_pos.mpr h), s.deg_sp, width, max_eq_left (sub_pos.mpr h).le]
  constructor <;> intro H <;> linarith

end

/-- `CloseTo`, in interval [-T,0], is unchanged if the test is made
in another interval of the same positive duration; and implies the test
in any interval of shorter positive duration. -/
public theorem shortenClose [HaveCanSpec] {B : Base} [B.Valid] {v : B.R.Place}
    {E : B.R.Bundle} {U V : E.Cut} {ε c d : ℝ}
    (h : (1-ε) * v.len (v.canSpec.sp c d E U).obj ≤
      v.len (v.canSpec.sp c d E U ⊓ v.canSpec.sp c d E V).obj)
    {a b : ℝ} (ha : a < b) (hb : b - a ≤ d - c) :
    (1-ε) * v.len (v.canSpec.sp a b E U).obj ≤
      v.len (v.canSpec.sp a b E U ⊓ v.canSpec.sp a b E V).obj := by
  have ht := sub_pos.mpr ha
  have hT := ht.trans_le hb
  rw [bound _ _ _ (sub_pos.mp hT)] at h
  rw [bound _ _ _ ha]
  exact (v.canSpec.monotoneOn_gap U V ht hT hb).trans h

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
