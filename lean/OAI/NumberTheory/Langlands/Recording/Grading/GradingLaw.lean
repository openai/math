module

public import OAI.NumberTheory.Langlands.Recording.Grading
public import OAI.NumberTheory.Langlands.ScoreSpace

import OAI.NumberTheory.Langlands.PiScoreSpace
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace

public section
namespace OAI.NumberTheory.Langlands.Recording.Grading

variable {I : Type*} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {N : I → Type*} [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)] [∀ i, CutOK (N i)]
  {r : ℝ} {f : Score L → ∀ i, Score (N i)}

lemma l1 [Finite I] (h : Grading r f) {F : Score L} (hf : F.L1) (i) :
    (f F i).L1 := by
  obtain ⟨p,rfl,hp⟩ := h
  have := p.l1_mapScore hf
  rw [← hp, Score.l1_pi] at this
  exact this i

lemma l2 [Finite I] (h : Grading r f) {F : Score L} (hf : F.L2) (i) :
    (f F i).L2 := by
  obtain ⟨p,rfl,hp⟩ := h
  have := p.l2_mapScore hf
  rw [← hp, Score.l2_pi] at this
  exact this i

variable [Fintype I]

lemma sum_mean (h : Grading r f) {F : Score L} (hf : F.L1) :
    ∑ i, (f F i).mean = r * F.mean := by
  obtain ⟨p,rfl,hp⟩ := h
  have he := Score.mean_eq_sum (p.l1_mapScore hf)
  rw [p.mean_mapScore, ← hp] at he
  exact he.symm


lemma sum_pair_self (h : Grading r f) {F : Score L} (hf : F.L2) :
    ∑ i, (f F i).pair (f F i) = r * F.pair F := by
  obtain ⟨p,rfl,hp⟩ := h
  have he := Score.pair_self_eq_sum (p.l2_mapScore hf)
  rw [p.pair_self, ← hp] at he
  exact he.symm

lemma sum_d2_sq (h : Grading r f) {F G : Score L} (hf : F.L2) (hg : G.L2) :
    ∑ i, (f F i).d2 (f G i) ^ 2 ≤ r * F.d2 G ^ 2 := by
  obtain ⟨p,rfl,hp⟩ := h
  have he := p.d2_sq_le hf hg
  rw [Score.d2_sq_eq_sum (p.l2_mapScore hf) (p.l2_mapScore hg), ← hp, ← hp] at he
  exact he

end OAI.NumberTheory.Langlands.Recording.Grading
