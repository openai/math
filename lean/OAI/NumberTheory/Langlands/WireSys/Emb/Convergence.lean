module

public import OAI.NumberTheory.Langlands.WireSys.Emb.LimitLocus
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Locus of convergence of a family of embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace Emb

open Filter Topology

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C} {ι : Type*}
variable (l : Filter ι) (f : ι → S.Emb T)

/-- Locus where the images have a limit. -/
def convergenceLocus : S.Sub where
  mem p := ∃ q, Tendsto (fun i => f i p) l (𝓝 q)
  top {_} := by simp only [RawPP.Hom.app_top]; exact ⟨_, tendsto_const_nhds⟩
  bot {_} := by simp only [RawPP.Hom.app_bot]; exact ⟨_, tendsto_const_nhds⟩
  inf {X} _ _ := by
    let := RankMetric.topologicalLattice (T.pred X)
    simp only [RawPP.Hom.app_inf]
    exact fun ⟨_, hp⟩ ⟨_, hq⟩ => ⟨_, hp.inf_nhds hq⟩
  sup {X} _ _ := by
    let := RankMetric.topologicalLattice (T.pred X)
    simp only [RawPP.Hom.app_sup]
    exact fun ⟨_, hp⟩ ⟨_, hq⟩ => ⟨_, hp.sup_nhds hq⟩
  map k _ := by
    simp only [RawPP.Hom.app_map]
    exact fun ⟨_, hp⟩ => ⟨_, ((T.continuous_map k).tendsto _).comp hp⟩
  pre k _ := by
    simp only [RawPP.Hom.app_pre]
    exact fun ⟨_, hp⟩ => ⟨_, ((T.continuous_pre k).tendsto _).comp hp⟩
  cyl Y _ _ := by
    simp only [app_cyl]
    exact fun ⟨_, hp⟩ => ⟨_, ((T.continuous_cyl Y).tendsto _).comp hp⟩

theorem mem_convergenceLocus (p : S.pred X) :
    (convergenceLocus l f).mem p ↔ ∃ q, Tendsto (fun i => f i p) l (𝓝 q) := Iff.rfl

variable [NeBot l]

theorem attainClosed_convergenceLocus [T.Complete] :
    (convergenceLocus l f).AttainClosed := by
  intro X p hp
  change ∃ q, l.map (fun i => f i p) ≤ 𝓝 q
  rw [← cauchy_iff_exists_le_nhds, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have h : 0 < ε/3 := by positivity
  obtain ⟨Y, q, hY, ⟨_, hq⟩, d⟩ := hp _ h
  obtain ⟨t, ht, td⟩ := (Metric.cauchy_iff.mp (cauchy_iff_exists_le_nhds.mpr
    ⟨_, show l.map (fun i => f i q) ≤ _ from hq⟩)).2 _ (mul_pos h hY)
  refine ⟨(fun i => f i p) '' {i | f i q ∈ t}, image_mem_map ht, ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  exact dist_app_lt _ _ _ hY d (td _ hi _ hj)

theorem exists_limit (h : convergenceLocus l f = ⊤) :
    ∃ g : S.Emb T, Tendsto f l (𝓝 g) := by
  have : ∀ ⦃X⦄ (p : S.pred X), ∃ q, Tendsto (fun i => f i p) l (𝓝 q) :=
    fun _ p => (mem_convergenceLocus ..).mp (by rw [h]; trivial)
  choose g hg using this
  let e : S.Emb T := {
    app := fun p => g p
    app_top := tendsto_nhds_unique (hg _) (by
      simp only [RawPP.Hom.app_top]; exact tendsto_const_nhds)
    app_bot := tendsto_nhds_unique (hg _) (by
      simp only [RawPP.Hom.app_bot]; exact tendsto_const_nhds)
    app_inf {X} p q := tendsto_nhds_unique (hg _) (by
      let := RankMetric.topologicalLattice (T.pred X)
      simp only [RawPP.Hom.app_inf]; exact (hg p).inf_nhds (hg q))
    app_sup {X} p q := tendsto_nhds_unique (hg _) (by
      let := RankMetric.topologicalLattice (T.pred X)
      simp only [RawPP.Hom.app_sup]; exact (hg p).sup_nhds (hg q))
    app_map k p := tendsto_nhds_unique (hg _) (by
      simp only [RawPP.Hom.app_map]
      exact ((T.continuous_map k).tendsto _).comp (hg p))
    app_pre k p := tendsto_nhds_unique (hg _) (by
      simp only [RawPP.Hom.app_pre]
      exact ((T.continuous_pre k).tendsto _).comp (hg p))
    app_cyl Y _ p := tendsto_nhds_unique (hg _) (by
      simp only [app_cyl]
      exact ((T.continuous_cyl Y).tendsto _).comp (hg p))
    rk_app p := tendsto_nhds_unique ((continuous_rk.tendsto _).comp (hg p))
      (by simp only [Function.comp_def, rk_app]; exact tendsto_const_nhds) }
  exact ⟨e, tendsto_iff.mpr hg⟩

end Emb
end OAI.NumberTheory.Langlands.WireSys
