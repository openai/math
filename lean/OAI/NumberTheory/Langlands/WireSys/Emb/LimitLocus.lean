module

public import OAI.NumberTheory.Langlands.WireSys.Emb.EmbTopology
public import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Checking convergence of embeddings on generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

namespace Emb

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C} {ι : Type*}
variable (l : Filter ι) (f : ι → S.Emb T) (g : S.Emb T)

/-- Where the family of embeddings tends to a proposed limit. -/
def limitLocus : S.Sub where
  mem p := Tendsto (fun i => f i p) l (𝓝 (g p))
  top {_} := by simp only [RawPP.Hom.app_top]; exact tendsto_const_nhds
  bot {_} := by simp only [RawPP.Hom.app_bot]; exact tendsto_const_nhds
  inf {X} _ _ hp hq := by
    let := RankMetric.topologicalLattice (T.pred X)
    simp only [RawPP.Hom.app_inf]
    exact hp.inf_nhds hq
  sup {X} _ _ hp hq := by
    let := RankMetric.topologicalLattice (T.pred X)
    simp only [RawPP.Hom.app_sup]
    exact hp.sup_nhds hq
  map k _ hp := by
    simp only [RawPP.Hom.app_map]
    exact ((T.continuous_map k).tendsto _).comp hp
  pre k _ hp := by
    simp only [RawPP.Hom.app_pre]
    exact ((T.continuous_pre k).tendsto _).comp hp
  cyl Y _ _ hp := by
    simp only [app_cyl]
    exact ((T.continuous_cyl Y).tendsto _).comp hp

theorem mem_limitLocus (p : S.pred X) :
    (limitLocus l f g).mem p ↔ Tendsto (fun i => f i p) l (𝓝 (g p)) := Iff.rfl

theorem attainClosed_limitLocus : (limitLocus l f g).AttainClosed := by
  intro X p hp
  rw [mem_limitLocus, Metric.tendsto_nhds]
  intro ε hε
  have h : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨Y, q, hY, hq, d⟩ := hp _ h
  rw [mem_limitLocus, Metric.tendsto_nhds] at hq
  exact (hq _ (mul_pos h hY)).mono fun i => (f i).dist_app_lt g p hY d

theorem tendsto_of_attain_top {U : S.Sub} (hu : U.attain = ⊤)
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → Tendsto (fun i => f i p) l (𝓝 (g p))) :
    Tendsto f l (𝓝 g) :=
  tendsto_iff.mpr fun _ _ =>
    Sub.attain_le h (attainClosed_limitLocus l f g) (by rw [hu]; trivial)

variable [TopologicalSpace ι]

/-- Locus where the family of embeddings is continuous. -/
def continuousLocus : S.Sub :=
  ⨅ i, limitLocus (𝓝 i) f (f i)

theorem attainClosed_continuousLocus : (continuousLocus f).AttainClosed :=
  Sub.attainClosed_iInf fun _ => attainClosed_limitLocus ..

theorem mem_continuousLocus (p : S.pred X) :
    (continuousLocus f).mem p ↔ Continuous fun i => f i p := by
  rw [continuousLocus, Sub.mem_iInf, continuous_iff_continuousAt]
  rfl

theorem continuous_of_attain_top {U : S.Sub} (hu : U.attain = ⊤)
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → Continuous fun i => f i p) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_of_attain_top _ _ _ hu (fun _ _ hp => (h hp).continuousAt)

end Emb
end OAI.NumberTheory.Langlands.WireSys
