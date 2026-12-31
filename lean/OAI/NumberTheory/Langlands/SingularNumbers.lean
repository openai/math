module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Generic singular numbers

For a morphism in a measured abelian category, take the law on the image
of source score minus target score. Raw mass (image length).
See P1 measurements:D:singular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped RankMetric

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X Y : C} {f : Mor X Y}

namespace Mor.Epic

variable (hf : f.Epic) (F : Score (Sb X))

def pushScore : Score (Sb Y) :=
  F.push f.push f.push_mono f.continuous_push f.push_bot (f.push_top.trans hf.range)

@[simp] theorem ge_pushScore (t : ℝ) : (hf.pushScore F).ge t = f.push (F.ge t) := rfl

@[simp] theorem gt_pushScore (t : ℝ) : (hf.pushScore F).gt t = f.push (F.gt t) := by
  simp only [pushScore, Score.gt_push]

end Mor.Epic

namespace Mor.Monic

variable (hf : f.Monic) (G : Score (Sb Y))

def pullScore : Score (Sb X) :=
  G.push f.pull f.pull_mono f.continuous_pull (f.pull_bot.trans hf.ker) f.pull_top

@[simp] theorem ge_pullScore (t : ℝ) : (hf.pullScore G).ge t = f.pull (G.ge t) := rfl

@[simp] theorem gt_pullScore (t : ℝ) : (hf.pullScore G).gt t = f.pull (G.gt t) := by
  simp only [pullScore, Score.gt_push]

end Mor.Monic

variable (F : Score (Sb X)) (G : Score (Sb Y))

def pairSingLaw (f : Mor X Y) : Measure (ℝ × ℝ) :=
  (f.factor_epic.pushScore F).pairLaw (f.range.incl_monic.pullScore G)

instance : IsFiniteMeasure (pairSingLaw F G f) := by unfold pairSingLaw; infer_instance

/-- Singular numbers of a scored arrow. -/
def singLaw (f : Mor X Y) : Measure ℝ :=
  (pairSingLaw F G f).map fun p => p.1 - p.2

instance : IsFiniteMeasure (singLaw F G f) := by unfold singLaw; infer_instance

end OAI.NumberTheory.Langlands
