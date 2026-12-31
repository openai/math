module

public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.LMS.ArithSetup
public import OAI.NumberTheory.Langlands.BTGaussian
import OAI.NumberTheory.Langlands.ChainSubgaussian
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Dyadic replication of Gaussian laws

P1 recession (replication) and realization section En. Iterated square
roots of a point in a local metric system. For Gaussianity we only
use dyadic replication (with convolution), not additional slice
presentations. For Gaussianity of minimizers, we use the dyadic Lindeberg
criterion instead of comparing third moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace OAI.NumberTheory.Langlands.LMS

section

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A : ℕ → Row C}

def IsSquare (e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)) (x : ∀ n, S (A n)) : Prop :=
  ∀ n, S.act (e n) (S.mul (x (n+1)) (x (n+1))) = x n

structure IsReplicated (e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)) (x : ∀ n, S (A n)) :
    Prop where
  square : S.IsSquare e x
  rk (n : ℕ) : rk (x n) = 0
  gaussian (n : ℕ) : IsGaussian (displacement 0 (x n))

lemma isSquare_zero (e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)) :
    S.IsSquare e (fun _ ↦ 0) := fun _ ↦ by simp

variable {S} {e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)} {x y : ∀ n, S (A n)}


namespace IsSquare

open Geometry.Langlands MeasureTheory.Langlands

lemma interp (hx : S.IsSquare e x) (hy : S.IsSquare e y) (t : ℝ) :
    S.IsSquare e (fun n ↦ Langlands.interp (x n) (y n) t) := fun n ↦ by
  rw [S.mul_interp, S.act_interp, hx n, hy n]

lemma squareChain (hx : S.IsSquare e x) (hy : S.IsSquare e y) (hs : S.Convolution) :
    SquareChain (fun n ↦ displacement (x n) (y n)) := by
  intro n
  dsimp only
  rw [convOrZero_eq_conv, ← hx n, ← hy n, ← hs]
  refine displacement_eq _ _ (integrable_displacement ..) (fun s ↦ ?_)
  rw [callPayoff_displacement, ← S.act_shift, S.gap_act]

lemma chain (hx : S.IsSquare e x) (hs : S.Convolution) :
    SquareChain (fun n ↦ displacement 0 (x n)) :=
  (S.isSquare_zero e).squareChain hx hs

lemma replicated_of_tail (hx : S.IsSquare e x) (hs : S.Convolution)
    (h : ∀ n, rk (x n) = 0) (ht : DyadicTail (fun n ↦ displacement 0 (x n))) :
    S.IsReplicated e x where
  square := hx
  rk := h
  gaussian := (hx.chain hs).gaussian_of_tail
    (fun n ↦ isCenteredL2_displacement (by simp) (by rw [h, S.rk_zero])) ht

lemma replicated (hx : S.IsSquare e x) (hs : S.Convolution)
    (h : ∀ n, rk (x n) = 0) (hg : IsGaussian (displacement 0 (x 0))) :
    S.IsReplicated e x where
  square := hx
  rk := h
  gaussian := (hx.chain hs).gaussian_of_zero
    (fun n ↦ isCenteredL2_displacement (by simp) (by rw [h, S.rk_zero])) hg


lemma replicated_of_mul_left (hx : S.IsSquare e x) (hs : S.Convolution)
    (h : ∀ n, rk (x n) = 0) {B : Row C} (y : S B) (hy : rk y = 0)
    (hg : IsGaussian (displacement 0 (S.mul (x 0) y))) : S.IsReplicated e x := by
  rw [← S.mul_zero_zero, hs] at hg
  exact ⟨hx, h, (hx.chain hs).gaussian_factor
    (fun n ↦ isCenteredL2_displacement (by simp) (by rw [h, S.rk_zero]))
    (isCenteredL2_displacement (by simp) (by rw [hy, S.rk_zero])) hg⟩

lemma replicated_of_mul_right (hx : S.IsSquare e x) (hs : S.Convolution)
    (h : ∀ n, rk (x n) = 0) {B : Row C} (y : S B) (hy : rk y = 0)
    (hg : IsGaussian (displacement 0 (S.mul y (x 0)))) : S.IsReplicated e x := by
  rw [← S.mul_zero_zero, hs] at hg
  apply hx.replicated_of_mul_left hs h y hy
  rw [← S.mul_zero_zero, hs, Measure.conv_comm]
  exact hg

end IsSquare

namespace IsReplicated

lemma centeredL2 (hx : S.IsReplicated e x) (n : ℕ) :
    IsCenteredL2 (displacement 0 (x n)) :=
  isCenteredL2_displacement (by simp) (by rw [hx.rk, S.rk_zero])

lemma dyadicTail (hx : S.IsReplicated e x) (hs : S.Convolution) :
    DyadicTail (fun n ↦ displacement 0 (x n)) :=
  (hx.square.chain hs).dyadicTail hx.centeredL2 (hx.gaussian _)


lemma map_sqrt (hx : S.IsReplicated e x) (hs : S.Convolution) (n : ℕ) :
    (displacement 0 (x n)).map (√(2 ^ n) * ·) = displacement 0 (x 0) :=
  (hx.square.chain hs).map_sqrt hx.centeredL2 (hx.gaussian _) n

lemma isGaussian_displacement (hx : S.IsReplicated e x) (hy : S.IsReplicated e y)
    (hs : S.Convolution) (n : ℕ) : IsGaussian (displacement (x n) (y n)) :=
  (hx.square.squareChain hy.square hs).gaussian_of_tail
    (fun _ ↦ isCenteredL2_displacement (by simp) (by rw [hx.rk, hy.rk]))
    ((hx.dyadicTail hs).symm.trans (hy.dyadicTail hs)) n

lemma interp (hx : S.IsReplicated e x) (hy : S.IsReplicated e y) (hs : S.Convolution)
    (t : ℝ) : S.IsReplicated e (fun n ↦ Langlands.interp (x n) (y n) t) := by
  rcases le_total t 0 with ht|ht
  · simp_rw [interp_of_nonpos _ _ ht]
    exact hx
  rcases le_total 1 t with ht'|ht'
  · simp_rw [interp_of_one_le _ _ ht']
    exact hy
  have : ∀ B, RankCC (S B) := fun _ ↦ BTMetric.rankCC _
  exact (hx.square.interp hy.square t).replicated_of_tail hs
    (fun n ↦ by rw [BT.rk_interp _ _ ht ht', hx.rk, hy.rk]; simp)
    ((hx.dyadicTail hs).displacement_interp (hy.dyadicTail hs) ht ht')

end IsReplicated

end


namespace ArithSetup.Theory

variable {C : Ac} [Tensor C] [Rows C] {V : Type} {D : ArithSetup C V} {S : EN.RefSpec V}
  {A : ℕ → Row C} {e : ∀ n, (A (n+1) * A (n+1)).Iso (A n)}

lemma isSquare_minimizer (h : D.Theory) (hA : ∀ n, D.Neutral (A n)) (hv : S.Valid D.wt)
    (z : ∀ n, D.Refs S (A n))
    (hz : ∀ i, (D.system _).IsSquare e (fun n ↦ z n i)) (hr : ∀ n i, rk (z n i) = 0) :
    D.G.IsSquare e (fun n ↦ D.minimizer S (z n)) := fun n ↦ by
  rw [← h.minimizer_mul (hA _) (hA _) hv _ _ (hr _) (hr _),
    ← h.minimizer_act (h.neutral_mul (hA _) (hA _)) (hA _) _ hv]
  exact congrArg _ (funext fun i ↦ hz i n)

lemma dyadicTail_minimizer (h : D.Theory) (hA : ∀ n, D.Neutral (A n))
    (hv : S.Valid D.wt) (z : ∀ n, D.Refs S (A n))
    (ht : ∀ i, DyadicTail (fun n ↦ displacement 0 (z n i))) :
    DyadicTail (fun n ↦ displacement 0 (D.minimizer S (z n))) := by
  have hb : 0 < 1 + ∑ i, S.w i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ ↦ hv.nonneg i))
  refine DyadicTail.of_le_sum _ (fun i ↦ 2 * S.w i) hb ht (fun n s hs ↦ ?_)

  rw [← dist_chop_eq_excTail _ _ (mul_nonneg hs.le hb.le)]
  simp_rw [← dist_chop_eq_excTail _ _ hs.le, mul_assoc (2 : ℝ), ← Finset.mul_sum]
  exact h.minimizer_tail (hA _) hv _ hs.le (by linarith)

lemma isReplicated_minimizer (h : D.Theory) (hc : D.G.Convolution)
    (hA : ∀ n, D.Neutral (A n)) (hv : S.Valid D.wt)
    (z : ∀ n, D.Refs S (A n))
    (hz : ∀ i, (D.system _).IsSquare e (fun n ↦ z n i)) (hr : ∀ n i, rk (z n i) = 0)
    (ht : ∀ i, DyadicTail (fun n ↦ displacement 0 (z n i))) :
    D.G.IsReplicated e (fun n ↦ D.minimizer S (z n)) :=
  (h.isSquare_minimizer hA hv z hz hr).replicated_of_tail hc
    (fun n ↦ by rw [h.rk_minimizer (hA n) hv]; simp [hr])
    (h.dyadicTail_minimizer hA hv z ht)

end ArithSetup.Theory

end OAI.NumberTheory.Langlands.LMS
