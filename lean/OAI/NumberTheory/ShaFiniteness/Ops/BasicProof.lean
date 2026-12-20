module

public import OAI.NumberTheory.ShaFiniteness.Ops.BasicTheory
import OAI.NumberTheory.ShaFiniteness.Ops.GridCash
import OAI.NumberTheory.ShaFiniteness.Tape.API
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

/-!
# Basic vertical price theorem

Finish the proof of `BasicPriceTheory`, with gate equivariance
from motion of histories and HN optimizers.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable [TapeTheory] [FlagTheory.{1}]

namespace FS
variable {D : Script} (S : FS D) {p : Nat.Primes} (hp : Unram D.K p)

lemma charges_act (g : Levels) (Q : VPlace D.K p → S.State) (k : Gate) :
    S.charges g (fun v => gateAct S.motion k (Q v)) =
      (S.charges g Q).instCut (S.tape.motion k) := by
  rw [charges_eq, charges_eq, Levels.instCut_rounds]
  congr 1
  funext v i
  rw [cut_gateAct]
  rfl

include hp

lemma gridPrice_act (g : Levels) (Q : VPlace D.K p → S.State) (k : Gate) :
    S.gridPrice g (fun v => gateAct S.motion k (Q v)) =
      gateAct S.motion k (S.gridPrice g Q) := by
  apply S.isometry_rawFlag.injective
  rw [S.rawFlag_act, S.raw_gridPrice _ _ hp, S.raw_gridPrice _ _ hp,
    S.charges_act, S.tape.price_motion, gateAct_shift]

private lemma extension_act (Q : VPlace D.K p → S.State) (k : Gate) :
    S.price (fun v => gateAct S.motion k (Q v)) =
      gateAct S.motion k (S.price Q) := by
  have cp : Continuous (S.price (p := p)) :=
    (S.simple_cashLaw hp).continuous_cashExtend _
  have ca := (isometry_gateAct (X := S.State) S.motion k).continuous
  have hc : IsClosed {Q : VPlace D.K p → S.State |
      S.price (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (S.price Q)} :=
    isClosed_eq (cp.comp' (continuous_pi fun i => ca.comp' (continuous_apply i))) (ca.comp' cp)
  refine closure_minimal ?_ hc (dense_simple.forall_mem _ Q)
  intro Q h
  obtain ⟨g,hg⟩ := exists_common_levels h
  have hk : ∀ v, g.Supports (gateAct S.motion k (Q v)) :=
    fun v => (hg v).push (S.motion k).toPush
  change S.price (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (S.price Q)
  rw [S.extension_grid hp hk, S.extension_grid hp hg, S.gridPrice_act hp]

private lemma pricing_proof : S.Pricing p where
  grid h := S.extension_grid hp h
  gain h B X := by
    refine le_of_le_of_eq ?_ (S.gain_eq h B (S.adm X))
    exact add_le_add le_rfl (S.le_gain (fun v => (h v).simple) _ X)
  law := S.cashLaw hp
  act := S.extension_act hp
  zero := S.extension_zero hp

end FS

theorem basicPriceTheory : BasicPriceTheory where
  has S _ hp := S.pricing_proof hp

end OAI.NumberTheory.ShaFiniteness
