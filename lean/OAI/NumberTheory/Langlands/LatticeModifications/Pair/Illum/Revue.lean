module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cine
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motor
public import OAI.NumberTheory.Langlands.LatticeModifications.RankCoinLaw.RankCoin
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Proof of projector service -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG

variable [InvitationLaw] [Law.Calc] [Law.PortCriterion] [CanvasLaw] [CastLaw]
variable [ScreenLaw] [RankCoinLaw] [Stock.StepLaw] [ZoomKit] [GridAPI] [Price.InitialAPI]

lemma projectorLaw : ProjectorLaw where
  run := by
    intro I _ _ f U F m O d w
    have := w.ci
    have v := w.prod.valid
    refine ⟨spool w.scenic.regionSeed.exists.choose_spec,?_,?_⟩
    · intro l h
      have c := RankCoinLaw.complete U (f.binding I)
      have t : (coinEye O l).Y.Tails := Heart.tails _ c
      exact ⟨⟨t,(v.look_draws O.c (t.toGood.withView h.scale)).some⟩⟩
    · intro g h r sharp films lens
      exact (r.perspective ⟨⟨v,sharp⟩,films,lens⟩ h).movie w.prod w.open

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
