module

public import OAI.NumberTheory.Langlands.Degree.CostDefs
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.Geometry.Langlands.ProxSupport

/-!
# Proximal points of scores (definitions)

P1 calculus:regularization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Proximal point for `D.cost` (use for square integrable HN, positive time). -/
def Degree.proxAt (D : Degree L) (t : ℝ) (x : Score2 L) : Score2 L :=
  (t.toNNReal • D + x.degree).hn2

lemma Degree.proxAt_one (D : Degree L) (x : Score2 L) :
    D.proxAt 1 x = (D + x.degree).hn2 := by
  simp [proxAt]

/-- A proximal point with sharp cost support on its thresholds too. -/
structure IsCutProx (f : Score2 L → EReal) (t : ℝ) (x y : Score2 L) : Prop extends
    IsProxSupport f t x y where
  eq_ge (s : ℝ) : let z := Score2.ind (y.ge s)
                  f z = ↑((pairing x z - pairing y z) / t : ℝ)
  eq_gt (s : ℝ) : let z := Score2.ind (y.gt s)
                  f z = ↑((pairing x z - pairing y z) / t : ℝ)

end OAI.NumberTheory.Langlands
