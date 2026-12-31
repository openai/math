module

public import OAI.NumberTheory.Langlands.RankMono.RankMonoExact
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.PairLayer
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Grading contracts score space

Cross terms can only increase (after scale), by evaluating first against a cut
and then against a score using layer integrals.
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RankMono

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M)

section Scores

variable {F G : Score L}

theorem pair_ind_le (hF : F.L1) (x : L) :
    f.scale * F.pair (.ind x) ≤ (f.mapScore F).pair (.ind (f x)) := by
  obtain ⟨h, e⟩ := Score.pair_ind_by_layer hF x
  obtain ⟨h', e'⟩ := Score.pair_ind_by_layer (f.l1_mapScore hF) (f x)
  rw [e, e', ← integral_const_mul]
  apply integral_mono (h.const_mul _) h'
  intro t
  dsimp only
  rw [mul_sub, mul_ite, mul_zero, ← f.rk_apply, ← f.rk_apply]
  exact sub_le_sub (rk_mono (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right))) le_rfl

theorem pair_le (hF : F.L2) (hG : G.L2) :
    f.scale * F.pair G ≤ (f.mapScore F).pair (f.mapScore G) := by
  obtain ⟨h, e⟩ := hF.pair_by_layer hG
  obtain ⟨h', e'⟩ := (f.l2_mapScore hF).pair_by_layer (f.l2_mapScore hG)
  rw [e, e', ← integral_const_mul]
  apply integral_mono (h.const_mul _) h'
  intro t
  dsimp only [Score.pairLayer]
  rw [mul_sub, mul_ite, mul_zero, mean_mapScore]
  exact sub_le_sub (f.pair_ind_le hF.l1 _) le_rfl

theorem pair_self (F : Score L) :
    (f.mapScore F).pair (f.mapScore F) = f.scale * F.pair F := by
  rw [Score.pair_self_eq_integral, Score.pair_self_eq_integral, law_mapScore,
    integral_smul_nnreal_measure]
  rfl

theorem d2_sq_le (hF : F.L2) (hG : G.L2) :
    (f.mapScore F).d2 (f.mapScore G) ^ 2 ≤ f.scale * F.d2 G ^ 2 := by
  rw [Score.d2_sq (f.l2_mapScore hF) (f.l2_mapScore hG), Score.d2_sq hF hG, pair_self, pair_self]
  linarith only [f.pair_le hF hG]

end Scores

variable (F G : Score2 L)

theorem dist_sq_le :
    dist (f.mapScore2 F) (f.mapScore2 G) ^ 2 ≤ f.scale * dist F G ^ 2 :=
  f.d2_sq_le F.l2 G.l2

theorem dist_le :
    dist (f.mapScore2 F) (f.mapScore2 G) ≤ Real.sqrt f.scale * dist F G := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  rw [mul_pow, Real.sq_sqrt f.scale_nonneg]
  exact f.dist_sq_le ..

theorem continuous_mapScore2 : Continuous f.mapScore2 :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt f.scale, Real.sqrt_nonneg _⟩)
    f.dist_le).continuous

@[simp] theorem mapScore2_constant (c : ℝ) :
    f.mapScore2 (.constant c) = .constant c :=
  Score2.toScore_injective (f.mapScore_constant c)

@[simp] theorem mapScore2_zero : f.mapScore2 0 = 0 := f.mapScore2_constant 0

@[simp] theorem mapScore2_ind (x : L) :
    f.mapScore2 (.ind x) = .ind (f x) := Score2.toScore_injective (f.mapScore_ind x)

@[simp] theorem mapScore2_scale (t : ℝ) :
    f.mapScore2 (F.scale t) = (f.mapScore2 F).scale t :=
  Score2.toScore_injective (f.mapScore_scale ..)

@[simp] theorem mapScore2_addConst (t : ℝ) :
    f.mapScore2 (F.addConst t) = (f.mapScore2 F).addConst t :=
  Score2.toScore_injective (f.mapScore_addConst ..)

theorem mapScore2_add (h : ∀ s t, f (F.ge s ⊓ G.ge t) = f (F.ge s) ⊓ f (G.ge t)) :
    f.mapScore2 (F + G) = f.mapScore2 F + f.mapScore2 G :=
  Score2.toScore_injective (f.mapScore_add h)

end OAI.NumberTheory.Langlands.RankMono
