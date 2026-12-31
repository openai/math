module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.ScoreWeak

/-! Dense-level tests for detecting limits and changing lattice. -/

public section

namespace OAI.NumberTheory.Langlands

variable {M : Type*} [CompleteLattice M]

lemma Score.ge_eq_of_dense (F : Score M) {D : Set ℝ} (hd : Dense D) (t : ℝ) :
    F.ge t = ⨅ s : D, ⨅ (_ : (s : ℝ) < t), F.ge s := by
  apply le_antisymm
  · exact le_iInf₂ fun s h => F.ge_antitone h.le
  · rw [F.ge_eq t]
    refine le_iInf₂ fun u hu => ?_
    obtain ⟨s,hs,h₁,h₂⟩ := hd.exists_between hu
    exact iInf₂_le_of_le (⟨s,hs⟩ : D) h₂ (F.ge_antitone h₁.le)

variable [Ranked M] [CutOK M]

namespace RankHom

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (f : RankHom L M)

lemma exists_mapScore (hp : 0 < f.scale) {F : Score M}
    (hd : Dense {t | F.ge t ∈ Set.range f}) : ∃ G, f.mapScore G = F := by
  let D := {t | F.ge t ∈ Set.range f}
  have : ∀ s : D, ∃ y, f y = F.ge s := fun s => s.property
  choose y hy using this
  let g (t) := ⨅ s : D, ⨅ (_ : (s : ℝ) < t), y s
  have h (t) : f (g t) = F.ge t := by
    rw [F.ge_eq_of_dense hd t]
    simp only [g, f.map_iInf, hy]
    rfl
  refine ⟨⟨g, fun t => ?_, ?_, ?_⟩,Score.ext (funext h)⟩
  · apply f.injective hp
    simp only [f.map_iInf, h]
    exact F.ge_eq t
  · apply f.injective hp
    simp only [f.map_iSup, h, map_top, Score.iSup_ge_eq_top]
  · apply f.injective hp
    simp only [f.map_iInf, h, map_bot, Score.iInf_ge_eq_bot]

end RankHom

namespace RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, Ranked (L i)] {c : I → ℝ} (R : RankLimit U L c M)

omit [CutOK M] in
lemma hasScore_iff_dense {f : ∀ i, Score (L i)} {F : Score M} :
    R.HasScore f F ↔ Dense {t | R (fun i => (f i).ge t) = F.ge t} := by
  constructor
  · exact fun h => F.dense_gt_eq_ge.mono fun _ ht => h.at_level ht
  · intro h
    apply HasScore.of_sandwich h
    · exact fun t ht s _ hts =>
        (F.gt_le_ge s).trans ((F.ge_antitone hts.le).trans_eq ht.symm)
    · exact fun _ _ _ hs hts => Eq.trans_le hs (F.ge_antitone hts.le)

end RankLimit
end OAI.NumberTheory.Langlands
