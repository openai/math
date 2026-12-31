module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Summer
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Flurry

/-!
# Climatic validation

Compact roof height, denominator clearance and residual tags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Filter FieldSetup Rates Tags.String _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

lemma climatic (roof : S.RoofLaws) (l : S.Scope p) : Climatic l := by
  intro L h K M g
  obtain ⟨level,hk,H,_,sub⟩ := roof.covers (g.lights (isCompact_singleton (x := M.g₀)))
  let tail (z : l.RootDay L.q.shape) := z.lat (Fin.last _)
  obtain ⟨n,t,ht,forecast⟩ := Flurry.forecast l L.q.shape (g.finite.image tail)
  refine ⟨⟨level,hk,n⟩,?_⟩
  have high : Tendsto (fun s => pot s 0.030) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  have slow : Tendsto cap atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [high.eventually (eventually_ge_atTop H),
    slow.inv_tendsto_atTop.eventually (ge_mem_nhds g.γ)] with s hs sg
  filter_upwards [Ioc_mem_nhdsGT (mul_pos ht (cap_pos s))] with ρ hρ
  intro X y pr label center
  refine ⟨pr.realized, S.roof_mono subset_rfl hs (sub label), ?_, ?_⟩
  · obtain ⟨z,hz,synch⟩ := center
    refine forecast _ (Set.mem_image_of_mem tail hz) _
      ((div_le_iff₀ (cap_pos _)).mpr hρ.2) _ X ?_
    have le : ρ / cap s ≤ M.γ * ρ := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right sg hρ.1.le
    rw [Scope.Plate.lat, pr.vertex]
    exact (Synch.mono synch le).lat _
  · intro i
    rw [pr.z]; simp

end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
