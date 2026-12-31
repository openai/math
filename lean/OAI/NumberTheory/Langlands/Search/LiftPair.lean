module

public import OAI.NumberTheory.Langlands.Search.Lift
public import Mathlib.Probability.Distributions.Gaussian.Basic
import OAI.NumberTheory.Langlands.Gaussian.NonnegComb
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Gaussian lifts: pairs

Superadditivity of the score pairing shows a lift preserves binary sums, since it
preserves the kernel (up to global scaling). No assumption on the two source
scores except L². Gaussianity of all nonnegative combinations then forces Gaussianity
of the pair law in the target.
-/

public section

namespace OAI.NumberTheory.Langlands.Search
open _root_.MeasureTheory ProbabilityTheory

variable {L S : Type} [CompleteLattice L] [Ranked L] [CompleteLattice S] [Ranked S]
  {ι : Type} [Fintype ι] {Λ : ℝ}

namespace IsTupleLift

variable {H : (ι → Score L) → Score S} (h : IsTupleLift Λ H)
include h

variable {F G : ι → Score L}

lemma l2 (hF : ∀ i, (F i).L2) : (H F).L2 := by
  rw [Score.L2, h.law hF]
  exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

lemma mean (hF : ∀ i, (F i).L2) : (H F).mean = 0 := by
  rw [Score.mean, h.law hF, integral_id_gaussianReal]

variable [CutOK L] [CutOK S]

lemma zero : H 0 = 0 := by
  have h0 : ∀ _ : ι, (0 : Score L).L2 := fun _ => Score.bounded_zero.l2
  apply Score.eq_of_d2_eq_zero (h.l2 (F := 0) h0) (Score.bounded_zero.l2)
  apply sq_eq_zero_iff.mp
  rw [Score.d2_zero_sq, h.pair (F := 0) (G := 0) h0 h0]
  simp [tuplePair]

lemma scale (hF : ∀ i, (F i).L2) (t : ℝ) :
    H (fun i => (F i).scale t) = (H F).scale t := by
  rcases le_total t 0 with ht | ht
  · simp only [Score.scale_neg_or_zero _ ht]
    exact h.zero
  let U := fun i => (F i).scale t
  have hU : ∀ i, (U i).L2 := fun i => (hF i).scale' t
  have f := h.l2 hF
  have u := h.l2 hU
  apply Score.eq_of_d2_eq_zero u (f.scale' t)
  apply sq_eq_zero_iff.mp
  rw [Score.d2_sq u (f.scale' t),
    Score.pair_scale _ _ ht, Score.scale_pair _ _ ht, Score.pair_scale _ _ ht,
    h.pair hU hU, h.pair hF hF, h.pair hU hF]
  simp only [tuplePair, U, Score.pair_scale _ _ ht, Score.scale_pair _ _ ht,
    ← Finset.mul_sum]
  ring

lemma add (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    H (F + G) = H F + H G := by
  have hU : ∀ i, ((F+G) i).L2 := fun i => (hF i).add' (hG i)
  have f := h.l2 hF
  have g := h.l2 hG
  have u := h.l2 hU
  symm
  apply Score.eq_of_d2_eq_zero (f.add' g) u
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [Score.d2_sq (f.add' g) u, Score.add_pair_self f g]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Score.pair_add_le f g u) zero_le_two) _) ?_

  rw [h.pair hF hF, h.pair hG hG, h.pair hF hG, h.pair hU hU,
    h.pair hF hU, h.pair hG hU]
  have q (i) :
      ((F+G) i).pair ((F+G) i) = (F i).pair ((F+G) i) + (G i).pair ((F+G) i) := by
    have x := (F i).realizes_fst (G i)
    have y := (F i).realizes_snd (G i)
    exact x.add_pair y (x.add y) (hF i) (hG i) (hU i)
  have same : tuplePair (F+G) (F+G) = tuplePair F (F+G) + tuplePair G (F+G) := by
    simp only [tuplePair, q, Finset.sum_add_distrib, add_div]
  rw [← add_div (tuplePair F (F+G)), ← same]
  simp only [tuplePair, Pi.add_apply, Score.add_pair_self (hF _) (hG _),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma isGaussian_pairLaw (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    IsGaussian ((H F).pairLaw (H G)) := by
  refine Gaussian.of_nonneg_pair fun a b ha hb => ?_
  let X i := (F i).scale a
  let Y i := (G i).scale b
  have x : ∀ i, (X i).L2 := fun i => (hF i).scale' a
  have y : ∀ i, (Y i).L2 := fun i => (hG i).scale' b
  have s : ∀ i, ((X+Y) i).L2 := fun i => (x i).add' (y i)

  have q := (((H F).realizes_fst (H G)).scale ha).add
    (((H F).realizes_snd (H G)).scale hb)
  rw [← Score.law_pairGrid, ← q.law, ← h.scale hF, ← h.scale hG, ← h.add x y,
    h.law s]
  infer_instance

end IsTupleLift

namespace IsGLift

variable {H : Score L → Score S} (h : IsGLift Λ H)
include h

lemma single : IsTupleLift Λ (fun F : Unit → Score L => H (F ())) where
  pos := h.pos
  den_pos := h.den_pos
  den_one := h.den_one
  law hF := by simpa [tuplePair] using h.law (hF ())
  pair hF hG := by simpa [tuplePair] using h.pair (hF ()) (hG ())

variable {F G : Score L}

lemma l2 (hF : F.L2) : (H F).L2 :=
  h.single.l2 (F := fun _ => F) fun _ => hF

lemma mean (hF : F.L2) : (H F).mean = 0 :=
  h.single.mean (F := fun _ => F) fun _ => hF

variable [CutOK L] [CutOK S]

lemma zero : H 0 = 0 := h.single.zero

lemma add (hF : F.L2) (hG : G.L2) : H (F+G) = H F + H G :=
  h.single.add (F := fun _ => F) (G := fun _ => G) (fun _ => hF) (fun _ => hG)

lemma scale (hF : F.L2) (t : ℝ) : H (F.scale t) = (H F).scale t :=
  h.single.scale (F := fun _ => F) (fun _ => hF) t

lemma isGaussian_pairLaw (hF : F.L2) (hG : G.L2) :
    IsGaussian ((H F).pairLaw (H G)) :=
  h.single.isGaussian_pairLaw (F := fun _ => F) (G := fun _ => G) (fun _ => hF) (fun _ => hG)

end IsGLift
end OAI.NumberTheory.Langlands.Search
