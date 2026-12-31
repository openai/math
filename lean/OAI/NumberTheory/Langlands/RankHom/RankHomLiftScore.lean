module

public import OAI.NumberTheory.Langlands.RankHomScore

public section

namespace OAI.NumberTheory.Langlands.RankHom

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankHom L M) (G : Score M)

/-- Range of the score map (positive scale). -/
theorem exists_mapScore_eq_iff (h : 0 < f.scale) :
    (∃ F, f.mapScore F = G) ↔ ∀ t, G.ge t ∈ Set.range f := by
  constructor
  · rintro ⟨F, rfl⟩ t
    exact ⟨_, f.ge_mapScore F t |>.symm⟩
  · intro hG
    choose u hu using hG
    have iff (x y) : x ≤ y ↔ f x ≤ f y := (f.le_iff_le h x y).symm
    let F : Score L :=
      { ge := u
        ge_eq := by
          intro t
          apply eq_of_forall_le_iff
          intro l
          rw [iff, hu, G.ge_eq]
          simp only [le_iInf_iff]
          exact forall₂_congr fun _ _ => by rw [iff l, hu]
        iSup_ge_eq_top := by
          apply eq_of_forall_ge_iff
          intro l
          rw [iSup_le_iff, iff ⊤, map_top, ← G.iSup_ge_eq_top, iSup_le_iff]
          exact forall_congr' fun t => by rw [iff, hu]
        iInf_ge_eq_bot := by
          apply eq_of_forall_le_iff
          intro l
          rw [le_iInf_iff, iff _ ⊥, map_bot, ← G.iInf_ge_eq_bot, le_iInf_iff]
          exact forall_congr' fun t => by rw [iff, hu] }
    exact ⟨F, Score.ext (funext hu)⟩

end OAI.NumberTheory.Langlands.RankHom
