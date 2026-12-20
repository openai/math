/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternSlice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
open scoped Classical
variable {I : Obj.{0}}

/-- Allowed words of cost at most d nominal ticks. -/
@[internal] def permit (w : Weight I) (d : ℕˢ) : IPred (IPred I) :=
  ★(fun r => Spectral.Pattern.accent w (fun _ => True) r ≤ d)

lemma permit_iff (w : Weight I) (d : ℕˢ) (r) :
    r ∈ permit w d ↔ accent w fullP r ≤ d := by standardize; rfl

/-- Mesh inflation by factor b. -/
@[internal] def inflate (w : Weight I) (b : ℝˢ) : Weight I :=
  opack fun i => hnceil ((w i)*b + 1)

lemma inflate_apply (w : Weight I) (b : ℝˢ) (i) :
    inflate w b i = hnceil ((w i)*b + 1) := by standardize; rfl

lemma inflate_budget [f : HFinite I] (w : Weight I) {b : ℝˢ} (pos : 0 < b)
    (d : ℕˢ) (r) (hr : r ∈ permit w d) :
    accent (inflate w b) fullP r ≤ hnceil (d*b + 2*hcard I) := by
  rw [permit_iff] at hr
  standardize with f pos hr
  let := Fintype.ofFinite I
  simp only [Spectral.Pattern.accent,finsum_eq_sum_of_fintype,true_and] at hr ⊢
  rw [Nat.card_eq_fintype_card,← Nat.cast_le (α := ℝ)]
  push_cast
  apply le_trans _ (Nat.le_ceil _)
  calc
    _ ≤ ∑ i, (((if r i then w i else 0 : ℕ) : ℝ)*b + 2) := by
        apply Finset.sum_le_sum; intro i _
        split
        · linarith [Nat.ceil_lt_add_one (show 0 ≤ (w i : ℝ)*b + 1 by positivity)]
        · simp
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card I : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) pos.le) le_rfl

end OAI.NumberTheory.RankCircuits.Harp.Pattern
