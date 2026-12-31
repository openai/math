module

public import OAI.NumberTheory.Langlands.WireSys.Tick
public import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.WireSys.ULSpec
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
import OAI.NumberTheory.Langlands.Law.Closed

/-!
# Asymptotic hearing
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Law
open scoped Topology

variable {N : Ac.{0}} [Tensor N] {S : WireSys N}
variable {I : Type} (U : UFrame I) {T : I → WireSys N}

theorem audible_of_specs [RankQuotients.{0}] [Abel N] [Measured N]
    (σ : ∀ i, S.Spec (T i))
    (d : ∀ {X} (x y : S.pred X),
      Tendsto (fun i => dist ((σ i).sp x) ((σ i).sp y)) U.f (𝓝 (dist x y)))
    (h : ∀ i, (T i).Audible) : S.Audible := by
  have b : Bdd U T := by
    intro X
    refine ⟨S.mass X, .of_forall fun i => ?_⟩
    exact le_of_eq (by simpa using (σ i).rk_sp (⊤ : S.pred X))
  obtain ⟨L, ⟨Q⟩⟩ := b.exists_ul
  let j := Q.liftSpec σ
  have e : ∀ {X} (x y : S.pred X), dist (j.sp x) (j.sp y) = dist x y :=
    fun x y => tendsto_nhds_unique (Q.tendsto_dist _ _) (d x y)
  have lim : Tendsto (fun i => (T i).tick.pull (σ i).cone) U.f (𝓝 S.tick) := by
    refine tendsto_pi_nhds.mpr fun t => ?_
    simp_rw [tick_pull]
    change Tendsto _ _ (𝓝 (rk (S.map _ _)))
    rw [← j.rk_sp, j.iso_map e, Q.liftSpec_sp, ← Q.cls_map]
    exact Q.tendsto_rk _
  exact isClosed_realizable.mem_of_tendsto lim (.of_forall fun i => Realizable.pull (h i) _)

end OAI.NumberTheory.Langlands.WireSys
