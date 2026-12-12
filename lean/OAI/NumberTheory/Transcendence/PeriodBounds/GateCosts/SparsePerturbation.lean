module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RankPerturbation
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.CanonicalComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Mask

/-!
# Sparse gate perturbations

Apply CentroidCosts.Mask after any such amplification as used by MetricCompletion, then use
the run extension property. Also closes MatchedTapLaws.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Filter Topology

public lemma AuxiliaryCompletion.sparse [OperatorBounds] [Stabilize.{1,1}] {ι : Type} {C : PriceSystem ι}
    {M : Mask (Safe C.mood)} {X Y : Safe C.mood}
    (g h : X ⇝ Y)
    (rk : Tendsto (fun i => ((g.mat i - h.mat i).rank : ℝ) / Y.dim i) C.U (𝓝 0))
    (x : AuxiliaryCompletion C M X) : run g x = run h x := by
  apply AuxiliaryCompletion.run_congr
  intro A y
  rw [← AdmissibleGate.act_hall, ← AdmissibleGate.act_hall]
  exact Twist.act_sparse C (g ⨷ idG).twist (h ⨷ idG).twist
    ((g ⨷ idG).active C) ((h ⨷ idG).active C)
    (Twist.sparse_par C g.twist h.twist (fun _ p => rk.eventually (ge_mem_nhds p)) A) y

namespace GateCosts

public theorem drip : PreservesMeans where
  sparse _ _ _ g h x rk := CoreState.val_injective (AuxiliaryCompletion.sparse g h rk x.val)

public theorem matchedTapLaws : MatchedTapLaws := by
  have := drip
  intro _ _ _ _ _ _
  exact ⟨fun _ => taps,fun _ _ _ => streams⟩

end GateCosts
end OAI.NumberTheory.Transcendence.PeriodBounds
