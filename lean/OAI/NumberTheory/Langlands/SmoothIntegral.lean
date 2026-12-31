module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.SmoothOrder
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Integrals of smooth vectors

Although the Fréchet space `π.Smooth` is not Banach, we may integrate
by jet coordinates. We don't need a measurable space structure on
`π.Smooth` (nor any separability hypothesis).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Topology Filter

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Closed subspaces are closed under integration. -/
lemma integral_mem_submodule_hilb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (S : Submodule ℂ E) (hc : IsClosed (S : Set E))
    {f : α → E} (hf : Integrable f μ) (hs : ∀ᵐ a ∂μ, f a ∈ S) :
    ∫ a, f a ∂μ ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL _ = 0
  rw [← S.mkQL.integral_comp_comm hf]
  exact (integral_congr_ae (hs.mono fun _ ha =>
    (Submodule.Quotient.mk_eq_zero S).mpr ha)).trans (integral_zero _ _)

/-- Closed subspaces in a product of Banach spaces are closed under coordinatewise integration. -/
lemma pi_integral_mem {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (S : Submodule ℂ (∀ i, E i)) (hc : IsClosed (S : Set (∀ i, E i)))
    {f : α → ∀ i, E i} (hf : ∀ i, Integrable (fun a => f a i) μ)
    (hs : ∀ᵐ a ∂μ, f a ∈ S) :
    (fun i => ∫ a, f a i ∂μ) ∈ S := by
  apply hc.closure_subset
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, U, hU, hsub⟩ := ht
  let r : (∀ i, E i) →ₗ[ℂ] (∀ i : I, E i) := LinearMap.pi (fun i => LinearMap.proj i.val)
  have hi (i : I) : Integrable (fun a => r (f a) i) μ := hf i
  have hm : ∫ a, r (f a) ∂μ ∈ (S.map r).topologicalClosure :=
    integral_mem_submodule_hilb _ (S.map r).isClosed_topologicalClosure
      (Integrable.of_eval hi)
      (hs.mono fun a ha => (S.map r).le_topologicalClosure ⟨f a, ha, rfl⟩)
  have hv : Set.univ.pi (fun i : I => U i) ∈ 𝓝 (∫ a, r (f a) ∂μ) :=
    set_pi_mem_nhds (Set.finite_univ) (fun i _ => by
      rw [eval_integral hi]
      exact hU i)
  obtain ⟨_, hz, z, hzs, rfl⟩ := mem_closure_iff_nhds.mp hm _ hv
  exact ⟨z, hsub (fun i hi => hz ⟨i, hi⟩ (Set.mem_univ _)), hzs⟩

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] (π : HilbRep G)

/-- Integrability of smooth vectors via jet coordinates. -/
def SIntegrable (μ : Measure α) (f : α → π.Smooth) : Prop :=
  ∀ xs, Integrable (fun a => (π.dρs xs (f a) : π)) μ

/-- Integral of smooth vectors, specified under `SIntegrable`. -/
def sIntegral (μ : Measure α) (f : α → π.Smooth) : π.Smooth :=
  Classical.epsilon fun v => (v : π) = ∫ a, (f a : π) ∂μ

variable {f : α → π.Smooth}

private lemma sIntegral_mem_aux (hf : π.SIntegrable μ f)
    (S : Submodule ℂ π.Smooth) (hc : IsClosed (S : Set π.Smooth)) (hs : ∀ᵐ a ∂μ, f a ∈ S) :
    π.sIntegral μ f ∈ S ∧ ∀ xs, (π.dρs xs (π.sIntegral μ f) : π) =
      ∫ a, (π.dρs xs (f a) : π) ∂μ := by
  let j := Smooth.jetTable π
  have hj : IsClosedEmbedding j :=
    ⟨(Smooth.isUniformEmbedding_jetTable π).isEmbedding, π.isClosed_range_jetTable⟩
  obtain ⟨v, hv, he⟩ := pi_integral_mem (S.map j) (hj.isClosedMap _ hc)
    (f := fun a => j (f a)) hf (hs.mono fun a ha => ⟨f a, ha, rfl⟩)
  have h0 : (v : π) = ∫ a, (f a : π) ∂μ := congrFun he []
  have hi : (π.sIntegral μ f : π) = ∫ a, (f a : π) ∂μ :=
    Classical.epsilon_spec (show ∃ w : π.Smooth, (w : π) = ∫ a, (f a : π) ∂μ from ⟨v, h0⟩)
  rw [Smooth.ext (hi.trans h0.symm)]
  exact ⟨hv, fun xs => congrFun he xs⟩

lemma sIntegral_mem (hf : π.SIntegrable μ f)
    {S : Submodule ℂ π.Smooth} (hc : IsClosed (S : Set π.Smooth)) (hs : ∀ᵐ a ∂μ, f a ∈ S) :
    π.sIntegral μ f ∈ S := (sIntegral_mem_aux π hf S hc hs).1

lemma val_dρs_sIntegral (hf : π.SIntegrable μ f) (xs : List (LieAlg G)) :
    (π.dρs xs (π.sIntegral μ f) : π) = ∫ a, (π.dρs xs (f a) : π) ∂μ :=
  (sIntegral_mem_aux π hf ⊤ isClosed_univ (Eventually.of_forall fun _ => Submodule.mem_top)).2 xs

lemma val_sIntegral (hf : π.SIntegrable μ f) :
    (π.sIntegral μ f : π) = ∫ a, (f a : π) ∂μ := π.val_dρs_sIntegral hf []

lemma sIntegrable_of_hasCompactSupport [TopologicalSpace α] [OpensMeasurableSpace α]
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) (hs : HasCompactSupport f) :
    π.SIntegrable μ f := by
  intro xs
  let T := π.sVal.comp (π.dρs xs)
  exact (T.continuous.comp hf).integrable_of_hasCompactSupport
    (hs.comp_left (map_zero T))

lemma sIntegrable_of_compactSpace [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
    [IsFiniteMeasureOnCompacts μ] (hf : Continuous f) : π.SIntegrable μ f :=
  π.sIntegrable_of_hasCompactSupport hf (HasCompactSupport.of_compactSpace _)

lemma SIntegrable.integrable_val {π : HilbRep G} {f : α → π.Smooth} (hf : π.SIntegrable μ f) :
    Integrable (fun a => (f a : π)) μ := hf []

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma SIntegrable.integrable {π : HilbRep G} {f : α → π.Smooth} (hf : π.SIntegrable μ f)
    (T : π.Smooth →L[ℂ] E) : Integrable (fun a => T (f a)) μ := by
  obtain ⟨s, L, h⟩ := π.exists_eq_sum_dρs T
  simp_rw [h]
  exact integrable_finsetSum s (fun xs _ => (L xs).integrable_comp (hf xs))

lemma map_sIntegral (hf : π.SIntegrable μ f) (T : π.Smooth →L[ℂ] E) :
    T (π.sIntegral μ f) = ∫ a, T (f a) ∂μ := by
  obtain ⟨s, L, h⟩ := π.exists_eq_sum_dρs T
  simp_rw [h, π.val_dρs_sIntegral hf]
  rw [integral_finsetSum _ (fun xs _ => (L xs).integrable_comp (hf xs))]
  exact Finset.sum_congr rfl fun xs _ => ((L xs).integral_comp_comm (hf xs)).symm

end

section

variable {H : Type*} [Group H] [TopologicalSpace H] [IsMatrixLie H] {σ : HilbRep H}

lemma SIntegrable.map {π : HilbRep G} {f : α → π.Smooth} (hf : π.SIntegrable μ f)
    (T : π.Smooth →L[ℂ] σ.Smooth) : σ.SIntegrable μ (fun a => T (f a)) :=
  fun xs => hf.integrable ((σ.sVal.comp (σ.dρs xs)).comp T)

lemma map_sIntegral_smooth (hf : π.SIntegrable μ f) (T : π.Smooth →L[ℂ] σ.Smooth) :
    T (π.sIntegral μ f) = σ.sIntegral μ (fun a => T (f a)) := by
  apply Smooth.ext
  rw [σ.val_sIntegral (hf.map T)]
  exact π.map_sIntegral hf (σ.sVal.comp T)

end

end HilbRep

end OAI.NumberTheory.Langlands
