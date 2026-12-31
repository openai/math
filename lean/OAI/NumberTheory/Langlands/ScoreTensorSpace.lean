module

public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Tensoring in the score space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)

namespace RankHom

theorem dist_mapScore2 (f : RankHom L M) (F H : Score2 L) :
    dist (f.mapScore2 F) (f.mapScore2 H) = Real.sqrt f.scale * dist F H :=
  f.d2_mapScore _ _

theorem lipschitz_mapScore2 (f : RankHom L M) :
    LipschitzWith (NNReal.mk (Real.sqrt f.scale) (Real.sqrt_nonneg _)) f.mapScore2 :=
  LipschitzWith.of_dist_le_mul fun _ _ => (f.dist_mapScore2 _ _).le

theorem continuous_mapScore2 (f : RankHom L M) : Continuous f.mapScore2 :=
  f.lipschitz_mapScore2.continuous

theorem mapScore2_mono (f : RankHom L M) : Monotone f.mapScore2 :=
  fun _ _ h => f.mapScore_mono h

end RankHom

theorem Score.L2.tensor {F : Score L} {G : Score M} (hf : F.L2) (hg : G.L2) :
    (P.tensor F G).L2 :=
  (hf.mapScore P.leftHom).add (hg.mapScore P.rightHom)

namespace IndepPair

section

variable (F : Score L) (G : Score M) (F' : Score L) (G' : Score M)

theorem d1_tensor_left :
    (P.tensor F G).d1 (P.tensor F' G) = rk (⊤ : M) * F.d1 F' := by
  have hj := P.joint_tensorGrid (F.pairGrid F') G.grid
  have hf := (F.realizes_fst F').tensor P G.realizes
  have hf' := (F.realizes_snd F').tensor P G.realizes
  have hl := ((F.realizes_fst F').mapGrid _).fst hj
  have hl' := ((F.realizes_snd F').mapGrid _).fst hj
  rw [hf.d1 hf', ← P.leftHom_scale, ← RankHom.d1_mapScore, hl.d1 hl']
  simp only [add_sub_add_right_eq_sub]

theorem d1_tensor_right :
    (P.tensor F G).d1 (P.tensor F G') = rk (⊤ : L) * G.d1 G' := by
  simpa only [swap_tensor] using P.swap.d1_tensor_left G F G'

theorem d2_tensor_left :
    (P.tensor F G).d2 (P.tensor F' G) = Real.sqrt (rk (⊤ : M)) * F.d2 F' := by
  have hj := P.joint_tensorGrid (F.pairGrid F') G.grid
  have hf := (F.realizes_fst F').tensor P G.realizes
  have hf' := (F.realizes_snd F').tensor P G.realizes
  have hl := ((F.realizes_fst F').mapGrid _).fst hj
  have hl' := ((F.realizes_snd F').mapGrid _).fst hj
  rw [hf.d2 hf', ← P.leftHom_scale, ← RankHom.d2_mapScore, hl.d2 hl']
  simp only [add_sub_add_right_eq_sub]

theorem d2_tensor_right :
    (P.tensor F G).d2 (P.tensor F G') = Real.sqrt (rk (⊤ : L)) * G.d2 G' := by
  simpa only [swap_tensor] using P.swap.d2_tensor_left G F G'

end

variable (F : Score2 L) (G : Score2 M) (F' : Score2 L) (G' : Score2 M)

/-- Tensor for square-integrable scores. -/
def tensor2 : Score2 N :=
  ⟨P.tensor F G, F.l2.tensor P G.l2⟩

@[simp] theorem toScore_tensor2 : (P.tensor2 F G).toScore = P.tensor F G := rfl

theorem dist_tensor2_left :
    dist (P.tensor2 F G) (P.tensor2 F' G) = Real.sqrt (rk (⊤ : M)) * dist F F' :=
  P.d2_tensor_left _ _ _

theorem dist_tensor2_right :
    dist (P.tensor2 F G) (P.tensor2 F G') = Real.sqrt (rk (⊤ : L)) * dist G G' :=
  P.d2_tensor_right _ _ _

theorem dist_tensor2_le :
    dist (P.tensor2 F G) (P.tensor2 F' G') ≤
      Real.sqrt (rk (⊤ : M)) * dist F F' + Real.sqrt (rk (⊤ : L)) * dist G G' := by
  simpa only [dist_tensor2_left, dist_tensor2_right] using
    dist_triangle (P.tensor2 F G) (P.tensor2 F' G) (P.tensor2 F' G')

theorem lipschitz_tensor2 :
    LipschitzWith (NNReal.mk (Real.sqrt (rk (⊤ : M)) + Real.sqrt (rk (⊤ : L)))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (fun p : Score2 L × Score2 M => P.tensor2 p.1 p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => (P.dist_tensor2_le ..).trans ?_
  rw [NNReal.coe_mk, add_mul, Prod.dist_eq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.sqrt_nonneg _))

theorem continuous_tensor2 :
    Continuous (fun p : Score2 L × Score2 M => P.tensor2 p.1 p.2) :=
  P.lipschitz_tensor2.continuous

theorem tensor2_add :
    P.tensor2 (F + F') (G + G') = P.tensor2 F G + P.tensor2 F' G' :=
  Score2.toScore_injective (P.tensor_add _ _ _ _)

theorem tensor2_scale (t : ℝ) :
    P.tensor2 (F.scale t) (G.scale t) = (P.tensor2 F G).scale t :=
  Score2.toScore_injective (P.tensor_scale _ _ _)

@[simp] theorem tensor2_zero : P.tensor2 F 0 = P.leftHom.mapScore2 F :=
  Score2.toScore_injective (P.tensor_zero _)

@[simp] theorem zero_tensor2 : P.tensor2 0 G = P.rightHom.mapScore2 G :=
  Score2.toScore_injective (P.zero_tensor _)

variable {F G F' G'} in
theorem tensor2_mono (hf : F ≤ F') (hg : G ≤ G') : P.tensor2 F G ≤ P.tensor2 F' G' :=
  P.tensor_mono hf hg

end OAI.NumberTheory.Langlands.IndepPair
