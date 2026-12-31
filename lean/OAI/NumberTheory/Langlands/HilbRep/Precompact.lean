module

public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.NumberTheory.Langlands.Schatten.Compact
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.Continuity

/-! Precompact orbits from compact profile means. -/

public section

namespace OAI.NumberTheory.Langlands.HilbRep

open Set Filter _root_.MeasureTheory Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : HilbRep (TimeGroup G)}

lemma time_mean (P : Profile G) (t : Multiplicative ℝ) (x : H) :
    H.ρ (t, 1) (P.mean H x) = P.mean H (H.ρ (t, 1) x) := by
  rw [P.mean_apply, P.mean_apply, ← (H.ρ (t, 1)).integral_comp_comm (P.mean_integrable H x)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : (t, 1) * z⁻¹ = z⁻¹ * (t, 1) :=
    Prod.ext (mul_comm t z.1⁻¹) (by simp)
  dsimp only
  rw [ContinuousLinearMap.map_smul_of_tower, ← H.ρ_mul, ← H.ρ_mul, e]

lemma Unitary.precompact_of_compact_means (hu : H.Unitary)
    {ι : Type*} {l : Filter ι} [l.NeBot] (P : ι → Profile G)
    (hp : ∀ᶠ i in l, 0 < (P i).mass)
    (hs : ∀ U ∈ 𝓝 1, ∀ᶠ i in l, Function.support (P i) ⊆ U)
    (hc : ∀ᶠ i in l, IsCompactOperator ((P i).mean H)) (x : H) :
    IsCompact (closure (range (fun z => H.ρ z x))) := by
  apply TotallyBounded.isCompact_of_isComplete _ isClosed_closure.isComplete
  apply TotallyBounded.closure
  rw [Metric.totallyBounded_iff]
  intro ε he
  obtain ⟨i, hi, hc⟩ := (((Metric.tendsto_nhds.mp (Profile.tendsto_mean H P hp hs x))
    (ε / 2) (half_pos he)).and hc).exists
  have hK := IsCompactOperator.isCompact_closure_image_closedBall
    (f := ((P i).mean H).toLinearMap) hc ‖x‖
  let F (v : G × H) := H.ρ (1, v.1) ((P i).mass⁻¹ • v.2)
  have hF : Continuous F :=
    H.continuous_ρ_apply (continuous_const.prodMk continuous_fst)
      (continuous_const.smul continuous_snd)
  obtain ⟨s, fs, cs⟩ := Metric.totallyBounded_iff.mp
    (((isCompact_univ.prod hK).image hF).totallyBounded) (ε / 2) (half_pos he)
  refine ⟨s, fs, ?_⟩
  rintro _ ⟨z, rfl⟩
  let y := (P i).mass⁻¹ • (P i).mean H x
  obtain ⟨w, hw, hwy⟩ := mem_iUnion₂.mp (cs (a := H.ρ z y) (by
    refine ⟨(z.2, (P i).mean H (H.ρ (z.1, 1) x)), ⟨mem_univ _, subset_closure ⟨_, ?_, rfl⟩⟩, ?_⟩
    · simpa [Metric.mem_closedBall] using (hu (z.1, 1) x).le
    · dsimp only [F]
      rw [← time_mean, ← ContinuousLinearMap.map_smul_of_tower, ← H.ρ_mul,
        show (1, z.2) * (z.1, 1) = z by ext <;> simp]))
  refine mem_iUnion₂.mpr ⟨w, hw, (dist_triangle _ (H.ρ z y) _).trans_lt ?_⟩
  have hd : dist (H.ρ z x) (H.ρ z y) < ε / 2 := by
    rw [dist_comm, dist_eq_norm, ← map_sub, hu, ← dist_eq_norm]
    exact hi
  exact (add_lt_add hd hwy).trans_eq (add_halves ε)

attribute [local instance] InnerProductSpace.complexToReal

lemma Bessel.isCompactOperator {p : Profile G} {cost : ℝ}
    (h : H.Bessel p cost) : IsCompactOperator (p.mean H) := by
  let b := Schatten.basis ℝ H
  suffices hHS : Schatten.IsHS ((p.mean H).restrictScalars ℝ) from hHS.isCompactOperator
  rw [Schatten.isHS_iff b]
  apply summable_of_sum_le (c := 4 * cost) (fun _ => sq_nonneg _)
  intro s
  have he := b.orthonormal.comp (Subtype.val : s → _) Subtype.val_injective
  rw [← Finset.sum_attach]
  exact h he

end OAI.NumberTheory.Langlands.HilbRep
