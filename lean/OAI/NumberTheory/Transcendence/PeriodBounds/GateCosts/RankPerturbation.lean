module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization

/-!
# Low-rank perturbation spec

Vanishing-rank-fraction errors in gates on Dome. Also deals with
the remark about unitary errors after *Arithmetic estimates* Lemma F.2.
See CentroidCosts.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Filter Topology

/-- Low-rank perturbation freedom. -/
class PreservesMeans : Prop where
  sparse [OperatorBounds] [Stabilize.{1,1}] {ι : Type} (C : PriceSystem ι)
    (M : Mask (Safe C.mood)) {X : Safe C.mood}
    (g h : X ⇝ X) (x : Dome C M X)
    (rk : Tendsto (fun i => ((g.mat i - h.mat i).rank : ℝ) / X.dim i) C.U (𝓝 0)) :
    run g x = run h x

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
