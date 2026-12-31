module

public import OAI.NumberTheory.Langlands.IndepPair.DegreeTensor
public import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Reverse grid hypothesis for a family closed under paired flag additions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IndepPair

variable {L M N : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
  (P : IndepPair L M N)

def Stable (Good : Degree L → Degree M → Degree N → Prop) : Prop :=
  ∀ ⦃D E H⦄, Good D E H → ∀ {F : Score L} {G : Score M}, F.FiniteStep → G.FiniteStep →
    Good (D + F.degree) (E + G.degree) (H + (P.tensor F G).degree)

variable {P} {Good : Degree L → Degree M → Degree N → Prop}
  (hs : P.Stable Good) {D : Degree L} {E : Degree M} {H : Degree N}

include hs

theorem Stable.swap : P.swap.Stable (fun E D H => Good D E H) := by
  intro E D H h G F hg hf
  rw [swap_tensor]
  exact hs h hf hg

theorem Stable.left_cut (h : Good D E H) (x : L) (r : NNReal) :
    Good (D + r • Degree.cut x) E (H + r • Degree.cut (P.left x)) := by
  have e := hs h ((Score.finiteStep_ind x).scale r) Score.finiteStep_zero
  rw [tensor_zero, RankHom.mapScore_scale, RankHom.mapScore_ind, Score.degree_zero,
    add_zero, Score.degree_scale (Score.bounded_ind _).l2.l1,
    Score.degree_scale (Score.bounded_ind _).l2.l1, Score.degree_ind, Score.degree_ind] at e
  exact e

theorem Stable.left (h : Good D E H) (J : CutTilt L) :
    Good (D + J.degree) E (H + (J.refMap P.left).degree) := by
  induction J generalizing D H with
  | nil => simpa using h
  | cons p J ih =>
    rw [CutTilt.refMap_cons, CutTilt.degree_cons, CutTilt.degree_cons,
      ← add_assoc, ← add_assoc]
    exact ih (hs.left_cut h p.2 p.1)

theorem Stable.cylinders (h : Good D E H) (J : CutTilt L) (K : CutTilt M) :
    Good (D + J.degree) (E + K.degree) (H + (P.cylinders J K).degree) := by
  rw [IndepPair.cylinders, CutTilt.degree_append, ← add_assoc]
  exact hs.swap.left (hs.left h J) K

omit hs [CutOK L] [CutOK M] [CutOK N] in
theorem RectRule.leftLower (hr : P.RectRule D E H) : P.LeftLower D E H := by
  intro a ha
  rw [← P.rect_top a, hr _ _ ha E.top_ne_bot]

theorem Stable.reverse (h : Good D E H) (hr : P.RectRule D E H)
    (hu : ∀ {D E H}, Good D E H → D.CallUpper E H) :
    P.Reverse D E H :=
  ⟨hr.leftLower, hr.swap.leftLower, fun J K _ _ => hu (hs.cylinders h J K)⟩

end OAI.NumberTheory.Langlands.IndepPair
