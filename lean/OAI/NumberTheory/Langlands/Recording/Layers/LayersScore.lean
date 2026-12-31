module

public import OAI.NumberTheory.Langlands.Recording.Layers
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Score.Score
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac RankMetric

variable {C : Ac} [Abel C] {X : C} {L : Type} [Finite L] [LinearOrder L] (P : Layers X L)

lemma cut_mono (l : L) : Monotone (P.cut l) :=
  fun _ _ h => (P.read l).push_mono ((P.inc l).pull_mono (sup_le_sup_right h _))

variable [Measured C]

lemma continuous_cut (l : L) : Continuous (P.cut l) :=
  (P.read l).continuous_push.comp <| (P.inc l).continuous_pull.comp <|
    continuous_id.sup continuous_const

variable [LengthComplete C]

/-- Score induced in a layer. Used only for valid presentations. -/
def score (l : L) (F : Score (Sb X)) : Score (Sb (P.obj l)) :=
  open Classical in
  if h : P.Valid then
    F.push _ (P.cut_mono l) (P.continuous_cut l) (h.cut_bot l) (h.cut_top l)
  else .constant 0

lemma Valid.ge_score {P : Layers X L} (h : P.Valid) (l : L) (F : Score (Sb X)) (t : ℝ) :
    (P.score l F).ge t = P.cut l (F.ge t) := by
  rw [score, dite_eq_left h]
  rfl

end OAI.NumberTheory.Langlands.Recording.Layers
