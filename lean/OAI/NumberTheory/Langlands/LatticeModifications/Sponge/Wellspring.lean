module

public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.Spigot
import OAI.NumberTheory.Langlands.Spigot.SpinStock
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Saturating year tubes for gates.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open Filter
open scoped Ac

theorem wellspring {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}]
    (C : I → Ac.{0}) [∀ i, Tensor (C i)] [∀ i, Abel (C i)]
    [∀ i, Measured (C i)] [∀ i, TensorMeasured (C i)] [∀ i, AllLengths (C i)] :
    Spigot.Supply (len (U.ranked C).cat) := by
  intro Y
  obtain ⟨d,hd⟩ := UFrame.CI.exists_tendsto U
  let P := U.ranked C
  refine Spigot.rotor_of_return P.qST d (rho := fun i => len (C i))
    (Y := P.repr Y) (fun i => ?_) ?_ ?_ ?_ ?_ (.refl _)
  · exact ⟨(len _).nonneg,(len _).iso,(len _).bip,len_tObj⟩
  · exact fun _ c h => AllLengths.exists_len c h.le
  · exact fun _ h => ⟨1, Eventually.of_forall h⟩
  · intro X h
    exact tendsto_nhds_unique (U.ranked_transfers C (P.q X))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).symm))
  intro X Y f g k h
  change P.q.map f = P.q.map g
  rw [← P.map_eval, ← P.map_eval]
  exact P.map_congr_ae _ _ ((hd.eventually (eventually_gt_atTop k)).mono (fun i hi => h i hi))

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
