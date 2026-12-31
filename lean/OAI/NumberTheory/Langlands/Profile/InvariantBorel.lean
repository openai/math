module

public import OAI.NumberTheory.Langlands.Profile.Basic
import OAI.NumberTheory.Langlands.Profile.ConvDense

/-!
# A Borel profile respecting equivalences
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open Filter _root_.MeasureTheory Set Function TimeGroup
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G]

/-- One Borel representative simultaneously respecting all local translation relations
of all representatives. -/
theorem invariant_borel (f : Profile G) {M : ℝ} (hb : ∀ x, f x ≤ M) :
    ∃ p : Profile G, p =ᵐ[kappa G] f ∧ support p ⊆ tsupport f ∧ (∀ x, p x ≤ M) ∧
      ∀ (r : TimeGroup G → ℝ), f =ᵐ[kappa G] r → ∀ x y,
        (∀ᶠ z in 𝓝 (1 : TimeGroup G), r (z⁻¹ * x) = r (z⁻¹ * y)) → p x = p y := by
  have hM : 0 ≤ M := (f.nonneg_apply 1).trans (hb 1)
  obtain ⟨k, -, -, -, supp, h, -⟩ := exists_approx_identity (G := G)
  let u n := (k n).convolve f
  have ht : TendstoInMeasure (kappa G) (fun n => (u n).toFun) atTop f := by
    have hi : Isometry (toL1 (G := G)) := fun _ _ => rfl
    exact (tendstoInMeasure_of_tendsto_Lp ((hi.continuous.tendsto f).comp (h f))).congr
      (fun n => (u n).integrable.coeFn_toL1) f.integrable.coeFn_toL1
  obtain ⟨φ, hφ, ae⟩ := ht.exists_seq_tendsto_ae
  let l x := liminf (fun n => u (φ n) x) atTop
  let g x := min M (max 0 (l x))
  have h₀ x : 0 ≤ g x := le_min hM (le_max_left ..)
  have hs : support g ⊆ tsupport f := by
    intro x
    contrapose!
    intro hx
    have h : Tendsto (fun z => z⁻¹ * x) (𝓝 1) (𝓝 x) := by
      have hc : Continuous (fun z => z⁻¹ * x) := continuous_inv.mul continuous_const
      simpa using hc.tendsto 1
    have hl : l x = 0 := by
      unfold l
      refine (liminf_congr ?_).trans (liminf_const 0)
      have hv : ∀ᶠ z in 𝓝 (1 : TimeGroup G), z⁻¹ * x ∉ tsupport f :=
        h ((isClosed_tsupport f).isOpen_compl.mem_nhds hx)
      filter_upwards [hφ.tendsto_atTop.eventually (supp _ hv)] with n hn
      unfold u
      rw [coe_convolve, mulConv_apply]
      refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
      by_cases h : k (φ n) z = 0
      · exact mul_eq_zero_of_left h _
      · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (hn h))
    simp [g, hl, hM]
  have hg : IsSignal g :=
    ⟨measurable_const.min (measurable_const.max (Measurable.liminf fun n => (u _).measurable)),
      .of_support_subset_isCompact f.hasCompactSupport hs,
      M, fun x => by rw [Real.norm_of_nonneg (h₀ x)]; exact min_le_left ..⟩
  refine ⟨⟨g, hg, h₀⟩, ?_, hs, fun x => min_le_left .., ?_⟩
  · change g =ᵐ[kappa G] f
    filter_upwards [ae] with x hx
    unfold g l
    rw [hx.liminf_eq,
      max_eq_right (f.nonneg_apply x), min_eq_right (hb x)]
  · intro r h x y hxy
    suffices l x = l y by exact congrArg (min M <| max 0 ·) this
    apply liminf_congr
    filter_upwards [hφ.tendsto_atTop.eventually (supp _ hxy)] with n hn
    unfold u
    rw [coe_convolve, mulConv_congr_ae_right _ h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h : k (φ n) z = 0
    · simp [h]
    · exact congrArg (_ * ·) (hn h)

end OAI.NumberTheory.Langlands.Profile
