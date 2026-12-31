module

public import OAI.NumberTheory.Langlands.Search.Lift
public import OAI.NumberTheory.Langlands.Search.GaussBasic
public import OAI.NumberTheory.Langlands.Grid.Cogrid

/-! Consequences of the single-score lift. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

section

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

/-- Properties derived for any Gaussian lift. -/
structure LiftProps (H : Score L → Score S) : Prop where
  l2 {F} (hF : Score.L2 F) : (H F).L2
  zero : H 0 = 0
  add {F G} (hF : Score.L2 F) (hG : Score.L2 G) :
    H (F + G) = H F + H G
  scale {F} (hF : Score.L2 F) (t : ℝ) :
    H (F.scale t) = (H F).scale t
  cogrid {ι : Type} [Finite ι] {F : ι → Score L} (hF : ∀ i, (F i).L2) :
    Grid.Cogrid F → Grid.Cogrid (fun i => H (F i))
  joint {ι Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {F : ι → Score L}
      (hF : ∀ i, (F i).L2) {G : Grid Ω S} {X : ι → Ω → ℝ} :
    (∀ i, G.Realizes (H (F i)) (X i)) → Joint G.law X
  pair_joint {F G} (hF : Score.L2 F) (hG : Score.L2 G) :
    ∃ E : GSpace ((H F).pairLaw (H G)), Prod.fst ∈ E.space ∧ Prod.snd ∈ E.space

end

class LiftResults : Prop where
  props {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
      [CompleteLattice S] [Ranked S] [CutOK S] {Λ} {H : Score L → Score S} :
    IsGLift Λ H → LiftProps H

lemma IsGLift.props [LiftResults] {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice S] [Ranked S] [CutOK S]
    {Λ} {H : Score L → Score S} (h : IsGLift Λ H) : LiftProps H :=
  LiftResults.props h

end OAI.NumberTheory.Langlands.Search
