module

public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public noncomputable section

/-! # Market bridge of negligible damage -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.EyeYear

open Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) (C : I → Ac.{0})
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {X Y : ∀ i, C i}
  (f : ∀ i, Mor (X i) (Y i))

lemma rung
    (y : (U.ranked C).ok Y)
    (k : Tendsto (fun i => (len _).sb (f i).ker) U.f (𝓝 0))
    (q : Tendsto (fun i => len _ (f i).range.quot) U.f (𝓝 0)) :
    ∃ x : (U.ranked C).ok X,
      ((U.ranked C).map ((U.ranked C).obj _ x) ((U.ranked C).obj _ y) f).IsIso := by
  have x : (U.ranked C).ok X := by
    obtain ⟨c,h⟩ := y
    refine ⟨1+c,?_⟩
    filter_upwards [h, k.eventually (ge_mem_nhds zero_lt_one)] with i hi hk
    rw [← (len _).ker_add_rk (f i)]
    exact add_le_add hk (((len _).rk_le_tgt _).trans hi)
  refine ⟨x,?_⟩
  have t := (U.ranked_transfers C).rk ((U.ranked C).obj _ x) ((U.ranked C).obj _ y) f
  refine Mor.Monic.isIso ((len_faithful _).monic_of_rk ?_) ((len_faithful _).epic_of_rk ?_)

  · have s := k.add t
    rw [zero_add] at s
    refine tendsto_nhds_unique s ((U.ranked_transfers C _).congr fun i => ?_)
    exact ((len _).ker_add_rk (f i)).symm
  · have s := t.add q
    rw [add_zero] at s
    refine tendsto_nhds_unique s ((U.ranked_transfers C _).congr fun i => ?_)
    exact ((len _).sb_add_quot (f i).range).symm

end OAI.NumberTheory.Langlands.LatticeModifications.EyeYear
