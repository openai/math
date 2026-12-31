module
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCool
import OAI.NumberTheory.Langlands.DG.Db.IntegerStepCost

/-! Raw calculation of reservoir fees. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir
open Depths DG Filter Topology
open scoped Ac

variable {I : Type} (U : UFrame I) (P : I → Cloud) (w : Width)
  [U.CI] [Serre.Available.{0}] [∀ i, QLinear (P i).C] [Db.Law] [BUP.Law] [Brew]

/-- Cost depends only on the
yearly calculation on the modules (e.g. by AperturePeriod). -/
theorem rate (M : (U.tank P w).cat) {d : ℝ} {r : I → ℝ}
    (hr : Tendsto r U.f (𝓝 1))
    (X Y : (pool U P w).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (h : ∀ᶠ i in U.f, (Db.price _).cost ((Db.up _).map (f i).cat) =
        2 * (r i * (len _).h (Win.incl (M.rep i)) d) / w) :
    (dPrice U P w).cost
      ((Db.stepUp U (ap P w)).map ((pool U P w).map X Y f).cat) =
        2 * U.gauge P M d / w := by
  refine tendsto_nhds_unique (Db.stepUp_cost ..) ?_
  rw [← one_mul (U.gauge P M d)]
  exact (((hr.mul (U.tendsto_gauge P M d)).const_mul 2).div_const _).congr'
    (h.mono (fun _ hi ↦ hi.symm))

end OAI.NumberTheory.Langlands.Reservoir
