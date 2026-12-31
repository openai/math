module

public import OAI.NumberTheory.Langlands.Profile.Mean
import OAI.NumberTheory.Langlands.Profile.MeanOps

/-!
# Recognition in Hilbert space

Analytic input for fc:ht:lift. The pairing rule extends to the closed span of the
references. Coupled with the squared norm bound from internal heights, this shows
norm convergence to the desired vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open Filter _root_.MeasureTheory TimeGroup
open scoped InnerProductSpace Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {l : Filter ι}

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pairings against references. -/
def HasPairings (p : Profile G) (w : E) (a : TimeGroup G → E) (S : Set E) : Prop :=
  ∀ y ∈ S, p.mass * ⟪w, y⟫_ℝ = ∫ z, p z * ⟪a z, y⟫_ℝ ∂kappa G

theorem HasPairings.eq_inner {p : Profile G} {w : E} {a : TimeGroup G → E} {S : Set E}
    (h : HasPairings p w a S) (ha : Continuous a) (y : E)
    (hy : y ∈ (Submodule.span ℝ S).topologicalClosure) :
    ⟪p.mass • w, y⟫_ℝ = ⟪∫ z, p z • a z ∂kappa G, y⟫_ℝ := by
  let u := ∫ z, p z • a z ∂kappa G
  let L := innerSL ℝ (p.mass • w)
  let R := innerSL ℝ u
  have hm : (Submodule.span ℝ S).topologicalClosure ≤
      L.toLinearMap.eqLocus R.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq L.continuous R.continuous)
    intro v hv
    change ⟪p.mass • w, v⟫_ℝ = ⟪u, v⟫_ℝ
    rw [real_inner_smul_left, h v hv, real_inner_comm v u]
    change _ = innerSL ℝ v u
    unfold u
    rw [← (innerSL ℝ v).integral_comp_comm (p.integrable_smul_continuous ha)]
    exact integral_congr_ae (.of_forall fun z => by
      change _ = ⟪v, p z • a z⟫_ℝ
      rw [real_inner_smul_right, real_inner_comm (a z) v])
  exact hm hy

/-- Recognition by a sharp family of pairings. -/
theorem recognize (P : ι → Profile G) (z : TimeGroup G) {a : TimeGroup G → E} (ha : Continuous a)
    (S : Set E) (hz : a z ∈ (Submodule.span ℝ S).topologicalClosure)
    (r : ℝ) (hr : ‖a z‖ ^ 2 = Real.exp z.1.toAdd * r)
    (hp : ∀ i, 0 < (P i).mass)
    (hs : ∀ U ∈ 𝓝 z, ∀ᶠ i in l, Function.support (P i) ⊆ U)
    (w : ι → E) (hw : ∀ i, HasPairings (P i) (w i) a S)
    (hb : ∀ i, ‖w i‖ ^ 2 ≤ ((P i).moment / (P i).mass) * r) :
    Tendsto w l (𝓝 (a z)) := by
  have h₁ : Tendsto (fun i => ⟪w i, a z⟫_ℝ) l (𝓝 (‖a z‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    refine Tendsto.congr' ?_ ((Profile.tendsto_mass_inv_integral P z (.of_forall hp)
      hs ha).inner tendsto_const_nhds)
    exact .of_forall fun i => by
      simp only [real_inner_smul_left, ← (hw i).eq_inner ha _ hz,
        inv_mul_cancel_left₀ (hp i).ne']
  have h₂ : Tendsto (fun i => (P i).moment / (P i).mass) l (𝓝 (Real.exp z.1.toAdd)) := by
    refine (Profile.tendsto_mass_inv_integral P z (.of_forall hp) hs
      (f := fun x => Real.exp x.1.toAdd) (by fun_prop)).congr' ?_
    exact .of_forall fun i => by simp [Profile.moment, div_eq_mul_inv, mul_comm]
  have h₃ := (((h₂.mul_const r).sub (h₁.const_mul 2)).add_const (‖a z‖^2))
  rw [← hr, show ‖a z‖^2 - 2*‖a z‖^2 + ‖a z‖^2 = 0 by ring] at h₃
  have h₄ : Tendsto (fun i => ‖w i - a z‖^2) l (𝓝 (0:ℝ)) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun i => by
      rw [norm_sub_sq_real]
      gcongr; exact hb i) h₃
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using h₄.sqrt

end

attribute [local instance] InnerProductSpace.complexToReal

/-- Recognition relative to a Hilbert subspace with motions. -/
theorem recognize_orbit [l.NeBot]
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (P : ι → Profile G) (j : F →ₗᵢ[ℂ] E) (D : TimeGroup G → F →L[ℂ] F)
    (hid : ∀ x, D 1 x = x)
    {a : TimeGroup G → E} (ha : Continuous a)
    (S : Set E) (hz : ∀ z, a z ∈ (Submodule.span ℝ S).topologicalClosure)
    (r : ℝ) (hr : ∀ z, ‖a z‖ ^ 2 = Real.exp z.1.toAdd * r)
    (hp : ∀ z i, 0 < ((P i).right z).mass)
    (hs : ∀ U ∈ 𝓝 1, ∀ᶠ i in l, Function.support (P i) ⊆ U)
    (w : ι → F)
    (hw : ∀ z i, HasPairings ((P i).right z) (j (D z (w i))) a S)
    (hb : ∀ z i, ‖j (D z (w i))‖ ^ 2 ≤
      (((P i).right z).moment / ((P i).right z).mass) * r) :
    ∃ v : F, Tendsto w l (𝓝 v) ∧ ∀ z, a z = j (D z v) := by
  have ht (z) : Tendsto (fun i => j (D z (w i))) l (𝓝 (a z)) := by
    refine recognize _ z ha S (hz z) r (hr z) (hp z) ?_ _ (hw z) (hb z)
    intro U hU
    have hc : Continuous (fun x => x * z) := continuous_id.mul continuous_const
    filter_upwards [hs _ (hc.continuousAt.preimage_mem_nhds (by simpa using hU :
      U ∈ 𝓝 (1*z)))] with i hi
    intro x hx
    have hmem : x * z⁻¹ ∈ Function.support (P i) := hx
    have : x * z⁻¹ * z ∈ U := hi hmem
    simpa using this
  have h₁ := ht 1
  simp only [hid] at h₁
  obtain ⟨v,hv⟩ := j.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto h₁
    (.of_forall fun i => ⟨_, rfl⟩)
  have hv' : Tendsto w l (𝓝 v) := j.isometry.isEmbedding.tendsto_nhds_iff.mpr (by rwa [hv])
  exact ⟨v, hv', fun z => tendsto_nhds_unique (ht z)
    ((j.continuous.comp (D z).continuous).continuousAt.tendsto.comp hv')⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
