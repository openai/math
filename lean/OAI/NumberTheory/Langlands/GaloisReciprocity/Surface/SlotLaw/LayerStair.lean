module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Stair
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer

/-!
# Staircases and layers agree
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

variable {K : Sky} {S : Static} {F : Surface K S} {A : Alphabet}

public theorem SlotLaw.layer_eq_stair (h : F.SlotLaw) (X : Shape K) (d : S.Flag A) :
    F.layer X d = F.stair X d := by
  rw [h.layer_eq_iSup, stair]
  refine le_antisymm (iSup₂_le fun t _ => le_iSup_of_le t le_rfl) ?_
  refine iSup_le fun t => ?_
  rcases le_total t 0 with h₀|h₀
  · rw [h.early_bot X h₀, bot_inf_eq]; exact bot_le
  rcases le_total t 1 with h₁|h₁
  · exact le_iSup₂_of_le t ⟨h₀,h₁⟩ le_rfl
  refine le_iSup₂_of_le 1 ⟨zero_le_one,le_rfl⟩ (inf_le_inf ?_ ?_)
  · rw [h.early_top X le_rfl]; exact le_top
  · exact Stair.mono_st _ _ (d.ge_antitone h₁)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
