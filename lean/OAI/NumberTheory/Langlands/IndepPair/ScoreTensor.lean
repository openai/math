module

public import OAI.NumberTheory.Langlands.IndepPair
public import OAI.NumberTheory.Langlands.RankHomScore

/-!
# External products of scores

Basic definitions and coherence, via strict thresholds. See also `ScoreTensorGrid`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)
  (F : Score L) (G : Score M)

open scoped RankMetric

omit [CutOK N] in
theorem rect_iSup {ι : Sort*} (x : L) (y : ι → M) :
    P.rect x (⨆ i, y i) = ⨆ i, P.rect x (y i) :=
  letI := Ranked.metricSpace M
  letI := Ranked.metricSpace N
  map_iSup_of_continuous (f := P.rect x) (continuous_const.inf P.rightHom.continuous)
    (P.rect_bot x) (P.rect_sup x) _

omit [CutOK N] in
theorem iSup_rect {ι : Sort*} (x : ι → L) (y : M) :
    P.rect (⨆ i, x i) y = ⨆ i, P.rect (x i) y := by
  simpa only [swap_rect] using P.swap.rect_iSup y x

/-- External product score. -/
def tensor : Score N :=
  P.leftHom.mapScore F + P.rightHom.mapScore G

theorem gt_tensor (t : ℝ) :
    (P.tensor F G).gt t =
      ⨆ a, ⨆ b, ⨆ (_ : t < a + b), P.rect (F.ge a) (G.ge b) := by
  rw [tensor, Score.gt_add, iSup_prod]
  rfl

theorem rect_le_gt_tensor {t a b : ℝ} (h : t < a + b) :
    P.rect (F.ge a) (G.ge b) ≤ (P.tensor F G).gt t := by
  rw [gt_tensor]
  exact le_iSup₂_of_le a b (le_iSup_of_le h le_rfl)

theorem rect_le_ge_tensor (a b : ℝ) :
    P.rect (F.ge a) (G.ge b) ≤ (P.tensor F G).ge (a + b) := by
  rw [(P.tensor F G).ge_eq_iInf_gt]
  exact le_iInf₂ fun _ => P.rect_le_gt_tensor F G

theorem tensor_le_iff (H : Score N) :
    P.tensor F G ≤ H ↔ ∀ a b, P.rect (F.ge a) (G.ge b) ≤ H.ge (a + b) := by
  refine ⟨fun h a b => (P.rect_le_ge_tensor _ _ _ _).trans (h _),
    fun h => Score.le_iff_gt.mpr fun t => ?_⟩
  rw [gt_tensor]
  exact iSup₂_le fun a b => iSup_le fun h' => (h a b).trans (H.ge_le_gt h')

theorem tensor_mono {F F' : Score L} {G G' : Score M} (hf : F ≤ F') (hg : G ≤ G') :
    P.tensor F G ≤ P.tensor F' G' :=
  (P.tensor_le_iff _ _ _).mpr fun _ _ =>
    (P.rect_mono (hf _) (hg _)).trans (P.rect_le_ge_tensor _ _ _ _)

theorem swap_tensor : P.swap.tensor G F = P.tensor F G := by
  apply le_antisymm
  · refine (tensor_le_iff _ _ _ _).mpr fun a b => ?_
    rw [swap_rect, add_comm]
    exact rect_le_ge_tensor ..
  · refine (tensor_le_iff _ _ _ _).mpr fun a b => ?_
    rw [← P.swap_rect, add_comm]
    exact rect_le_ge_tensor ..

theorem gt_tensor_left (t : ℝ) :
    (P.tensor F G).gt t = ⨆ b, P.rect (F.gt (t - b)) (G.ge b) := by
  rw [gt_tensor]
  simp only [Score.gt, iSup_rect, sub_lt_iff_lt_add]
  exact iSup_comm

variable {L' M' N' : Type*}
  [CompleteLattice L'] [Ranked L'] [CutOK L']
  [CompleteLattice M'] [Ranked M'] [CutOK M']
  [CompleteLattice N'] [Ranked N'] [CutOK N']

theorem mapScore_tensor (Q : IndepPair L' M' N')
    (f : RankHom L L') (g : RankHom M M') (k : RankHom N N')
    (h : ∀ x y, k (P.rect x y) = Q.rect (f x) (g y)) :
    k.mapScore (P.tensor F G) = Q.tensor (f.mapScore F) (g.mapScore G) := by
  apply Score.ext_gt
  intro t
  simp only [RankHom.gt_mapScore, gt_tensor, k.map_iSup, RankHom.ge_mapScore, h]

theorem gt_tensor_right (t : ℝ) :
    (P.tensor F G).gt t = ⨆ a, P.rect (F.ge a) (G.gt (t - a)) := by
  simpa only [swap_tensor, swap_rect] using P.swap.gt_tensor_left G F t

theorem tensor_assoc {X : Type*} [CompleteLattice X] [Ranked X] [CutOK X]
    (H : Score L')
    (A : IndepPair N L' N') (Q : IndepPair M L' M') (B : IndepPair L M' X)
    (k : RankHom N' X)
    (h : ∀ x y z, k (A.rect (P.rect x y) z) = B.rect x (Q.rect y z)) :
    k.mapScore (A.tensor (P.tensor F G) H) = B.tensor F (Q.tensor G H) := by
  apply Score.ext_gt
  intro t
  rw [RankHom.gt_mapScore, gt_tensor_left, B.gt_tensor_right]
  have e (a b c : ℝ) : t - a < b + c ↔ t - c < a + b := by
    rw [sub_lt_iff_lt_add, sub_lt_iff_lt_add, add_assoc a, add_comm a]
  simp only [gt_tensor, iSup_rect, rect_iSup, k.map_iSup, h]
  apply le_antisymm
  · exact iSup₂_le fun c a => iSup₂_le fun b h =>
      le_iSup₂_of_le a b (le_iSup₂_of_le c ((e a b c).mpr h) le_rfl)
  · exact iSup₂_le fun a b => iSup₂_le fun c h =>
      le_iSup₂_of_le c a (le_iSup₂_of_le b ((e a b c).mp h) le_rfl)

end OAI.NumberTheory.Langlands.IndepPair
