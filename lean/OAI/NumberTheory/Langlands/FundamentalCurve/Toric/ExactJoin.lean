module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueSort
import OAI.NumberTheory.Langlands.RankMonoHom
import OAI.NumberTheory.Langlands.Score.ThresholdSum
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# Pairs whose join specializes exactly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith}

/-- The join specializes exactly in this period. -/
def ExactJoin (v : R.Place) (T : ℝ) (A : R.Bundle) (X Y : A.Cut) : Prop :=
  sp v T A (X ⊔ Y) = sp v T A X ⊔ sp v T A Y

def Joint [Coherent R] (v : R.Place) (T : ℝ) (A : R.Bundle)
    (F G : Score A.Cut) : Prop :=
  ∀ t u, ExactJoin v T A (F.ge t) (G.ge u)

namespace ExactJoin

variable {A B : R.Bundle} {v : R.Place} [v.canSpec.Good] {T : ℝ}
  {X X' : A.Cut} {Y Y' : B.Cut}

lemma of_le (h : X ≤ X') : ExactJoin v T A X X' := by
  unfold ExactJoin sp
  rw [sup_eq_right.mpr h, sup_eq_right.mpr (v.canSpec.sp_mono _ _ _ h)]

omit [v.canSpec.Good] in
lemma symm (h : ExactJoin v T A X X') : ExactJoin v T A X' X := by
  unfold ExactJoin
  rw [sup_comm, h, sup_comm]

lemma inf_iff : ExactJoin v T A X X' ↔ sp v T A (X ⊓ X') = sp v T A X ⊓ sp v T A X' :=
  (v.canSpec.spMono (-T) 0 A).map_sup_iff_map_inf X X'


lemma tensor (h : ExactJoin v T A X X') (g : ExactJoin v T B Y Y') :
    ExactJoin v T (A.tensor B) (X.tensor Y) (X'.tensor Y') := by
  rw [inf_iff] at h g ⊢
  unfold sp at h g ⊢
  have e : X.tensor Y ⊓ X'.tensor Y' = (X ⊓ X').tensor (Y ⊓ Y') := by
    simp only [← Sb.rect_eq_tensor, IndepPair.rect_inf_rect]
  simp only [e, Specialization.sp_tensor, h, g, Place.lft_inf, Place.rgt_inf]
  ac_rfl

/-- Closure under making two-story rectangles with a common right chain step. -/
lemma stair {X₀ X₀' : A.Cut}
    (h₀ : ExactJoin v T A X₀ X₀') (h : ExactJoin v T A X X')
    (l : X₀ ≤ X) (l' : X₀' ≤ X') (Y : B.Cut) :
    ExactJoin v T (A.tensor B) (X₀.tensor ⊤ ⊔ X.tensor Y) (X₀'.tensor ⊤ ⊔ X'.tensor Y) := by
  have w (x y : A.Cut) (e : x ≤ y) :
      ExactJoin v T (A.tensor B) (x.tensor ⊤) (y.tensor Y) :=
    (of_le e).tensor (of_le le_top).symm
  unfold ExactJoin
  rw [sup_sup_sup_comm, ← Sb.sup_tensor, ← Sb.sup_tensor, w _ _ (sup_le_sup l l'),
    w _ _ l, w _ _ l', Sb.sup_tensor, Sb.sup_tensor, h.tensor (of_le le_rfl),
    h₀.tensor (of_le le_rfl)]
  exact sup_sup_sup_comm ..


lemma clear [Excess R] (p : Period v T) (n : A.Neutral)
    (hx : A.Clear X) (hy : A.Clear X') : ExactJoin v T A X X' := by
  change A.d X = 0 at hx
  change A.d X' = 0 at hy
  have r := p.excess_le (aid _) (X := X) (Y := X') (A := A) (B := A)
    (Bundle.d_ne_bot.mp (by simp [hx])) (Bundle.d_ne_bot.mp (by simp [hy]))
  rw [hx,hy,EReal.toReal_zero, sub_zero, sub_zero, Specialization.excessMap_aid] at r
  have g := r.trans (add_nonpos (EReal.toReal_nonpos (n.nonpos _))
    (EReal.toReal_nonpos (n.nonpos _)))
  rw [inf_iff]
  refine eq_of_le_of_rk_ge (le_inf (v.canSpec.sp_mono _ _ _ inf_le_left)
    (v.canSpec.sp_mono _ _ _ inf_le_right)) ?_
  rw [p.rk_sp]
  rw [Specialization.excess, p.len, p.width, sub_nonpos] at g
  exact g

end ExactJoin

namespace Joint

variable [Coherent R] {A B : R.Bundle} {v : R.Place} [v.canSpec.Good] {T : ℝ}
  {F G : Score A.Cut}

lemma free [Excess R] (p : Period v T) (n : A.Neutral)
    (f : Free A F) (g : Free A G) : Joint v T A F G :=
  fun _ _ => ExactJoin.clear p n (f _) (g _)


lemma ge_tensor_ind (F : Score A.Cut) (X : B.Cut) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (F.tensor ((Score.ind X).scale r)).ge t =
      (F.ge t).tensor ⊤ ⊔ (F.ge (t-r)).tensor X := by
  rw [Score.tensor, IndepPair.tensor, RankHom.mapScore_scale, RankHom.mapScore_ind,
    Score.ge_add_scale_ind _ _ hr, ← Sb.rect_eq_tensor, ← Sb.rect_eq_tensor,
    IndepPair.rect_top]
  rfl

lemma tensor_ind (h : Joint v T A F G) (X : B.Cut) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Joint v T (A.tensor B) (F.tensor ((Score.ind X).scale r))
      (G.tensor ((Score.ind X).scale s)) := by
  intro t u
  rw [ge_tensor_ind _ _ hr, ge_tensor_ind _ _ hs]
  exact (h t u).stair (h ..) (F.ge_antitone (by linarith)) (G.ge_antitone (by linarith)) _

lemma scale (h : Joint v T A F G) (r s : ℝ) :
    Joint v T A (F.scale r) (G.scale s) := by
  intro t u
  rcases le_or_gt r 0 with k|k
  · rw [Score.scale_neg_or_zero _ k, Score.zero_def, Score.ge_constant]
    split
    · exact (ExactJoin.of_le le_top).symm
    · exact ExactJoin.of_le bot_le
  rw [Score.ge_scale _ k]
  rcases le_or_gt s 0 with l|l
  · rw [Score.scale_neg_or_zero _ l, Score.zero_def, Score.ge_constant]
    split
    · exact ExactJoin.of_le le_top
    · exact (ExactJoin.of_le bot_le).symm
  rw [Score.ge_scale _ l]
  exact h _ _

end Joint
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
