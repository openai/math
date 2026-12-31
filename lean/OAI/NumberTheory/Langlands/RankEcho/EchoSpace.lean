module

public import OAI.NumberTheory.Langlands.EchoLaw
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.EchoOperations

/-! Eventual-exact realization of square-integrable scores. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RankEcho

open Filter

variable {I L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable [CompleteLattice M] [Ranked M] [CutOK M] {l : Filter I} [CountableInterFilter l]
variable (e : RankEcho l L M)

open scoped Classical in
/-- Realize a score, accurately at each fixed threshold almost everywhere. -/
def score2 (F : Score2 L) (i : I) : Score2 M :=
  if h : (e.score F i).L2 then ⟨_,h⟩ else 0

theorem score2_coe (F : Score2 L) :
    ∀ᶠ i in l, (e.score2 F i).toScore = e.score F i := by
  filter_upwards [e.score_law F] with i hi
  have h : (e.score F i).L2 := by
    rw [Score.L2, hi]
    exact F.l2
  rw [score2, dite_eq_left h]

theorem score2_ge (F : Score2 L) (t : ℝ) :
    ∀ᶠ i in l, (e.score2 F i).ge t = e.rep (F.ge t) i := by
  filter_upwards [e.score2_coe F, e.score_ge F t] with i h₁ h₂
  rw [h₁,h₂]

theorem score2_gt (F : Score2 L) (t : ℝ) :
    ∀ᶠ i in l, (e.score2 F i).gt t = e.rep (F.gt t) i := by
  filter_upwards [e.score2_coe F, e.score_gt F t] with i h₁ h₂
  rw [h₁,h₂]


theorem score2_eq (F : Score2 L) (G : I → Score2 M)
    (h : ∀ t, ∀ᶠ i in l, (G i).ge t = e.rep (F.ge t) i) :
    ∀ᶠ i in l, e.score2 F i = G i := by
  filter_upwards [e.score2_coe F, e.score_eq F (fun i => (G i).toScore) h] with i h₁ h₂
  exact Score2.toScore_injective (h₁.trans h₂)

theorem score2_law (F : Score2 L) :
    ∀ᶠ i in l, (e.score2 F i).law = F.law := by
  filter_upwards [e.score2_coe F, e.score_law F] with i h₁ h₂
  rw [h₁,h₂]

theorem score2_pairLaw (F G : Score2 L) :
    ∀ᶠ i in l, (e.score2 F i).pairLaw (e.score2 G i) = F.pairLaw G := by
  filter_upwards [e.score2_coe F, e.score2_coe G, e.score_pairLaw F G] with i h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem score2_dist (F G : Score2 L) :
    ∀ᶠ i in l, dist (e.score2 F i) (e.score2 G i) = dist F G := by
  filter_upwards [e.score2_pairLaw F G] with i hi
  change Score.d2 _ _ = Score.d2 _ _
  rw [Score.d2, hi]
  rfl

theorem score2_add (F G : Score2 L) :
    ∀ᶠ i in l, e.score2 (F + G) i = e.score2 F i + e.score2 G i := by
  filter_upwards [e.score2_coe (F + G), e.score2_coe F, e.score2_coe G, e.score_add F G]
    with i hsum h₁ h₂ h₃
  apply Score2.toScore_injective
  rw [hsum]
  change _ = (e.score2 F i).toScore + (e.score2 G i).toScore
  rw [h₁,h₂]
  exact h₃

end OAI.NumberTheory.Langlands.RankEcho
