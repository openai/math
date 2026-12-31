module

public import OAI.NumberTheory.Langlands.ScoreProd
public import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Laws of sums of flags; square-integrable sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open MeasureTheory

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}

namespace Score

theorem law_prod (F : Score (Sb X)) (G : Score (Sb Y)) :
    (F.prod G).law = F.law + G.law := by
  apply law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [ge_prod, Sb.rk_prod, measureReal_add_apply, F.isLaw.2, G.isLaw.2]

theorem l2_prod_iff (F : Score (Sb X)) (G : Score (Sb Y)) :
    (F.prod G).L2 ↔ F.L2 ∧ G.L2 := by
  rw [L2, law_prod]
  exact integrable_add_measure

theorem mean_prod {F : Score (Sb X)} {G : Score (Sb Y)} (h : F.L1) (g : G.L1) :
    (F.prod G).mean = F.mean + G.mean := by
  rw [mean, law_prod]
  exact integral_add_measure h g

end Score

namespace Score2

def prod (F : Score2 (Sb X)) (G : Score2 (Sb Y)) : Score2 (Sb (bip X Y)) :=
  ⟨F.toScore.prod G, (Score.l2_prod_iff ..).mpr ⟨F.l2, G.l2⟩⟩

@[simp] theorem toScore_prod (F : Score2 (Sb X)) (G : Score2 (Sb Y)) :
    (F.prod G).toScore = F.toScore.prod G := rfl

theorem prod_interval {F F' : Score2 (Sb X)} {G : Score2 (Sb Y)}
    {H : Score2 (Sb (bip X Y))} (h : F.prod G ≤ H) (h' : H ≤ F'.prod G) :
    ∃ F₀, prod F₀ G = H := by
  obtain ⟨F₀,e⟩ := Score.prod_interval (H := H.toScore) h h'
  have hf := ((Score.l2_prod_iff ..).mp (e.symm ▸ H.l2)).1
  exact ⟨⟨F₀,hf⟩, toScore_injective e⟩

end Score2
end OAI.NumberTheory.Langlands

