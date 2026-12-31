module

public import OAI.NumberTheory.Langlands.TensorRep
public import OAI.NumberTheory.Langlands.ContragredientPairing

/-!
# Tensor products and basic operations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open InnerProductSpace

variable {ι : Type} {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, WeaklyLocallyCompactSpace (G i)]
  (π : ∀ i, HilbRep (G i))

section
variable [Fintype ι]

lemma tensor_twist_ρ (χ : ∀ i, G i →ₜ* ℂˣ) (g : ∀ i, G i) :
    (tensor (fun i => (π i).twist (χ i))).ρ g =
      (∏ i, (χ i (g i) : ℂ)) • (tensor π).ρ g := by
  apply ContinuousLinearMap.ext_on (dense_tensorPure π)
  rintro _ ⟨x, rfl⟩
  let σ := fun i => (π i).twist (χ i)
  rw [smul_apply, ρ_tensorPure π]
  change (tensor σ).ρ g (tensorPure σ x) = _
  rw [ρ_tensorPure]
  exact (tensorPure π).map_smul_univ (fun i => (χ i (g i) : ℂ))
    (fun i => (π i).ρ (g i) (x i))

lemma isIso_tensor_twist (χ : ∀ i, G i →ₜ* ℂˣ) (η : (∀ i, G i) →ₜ* ℂˣ)
    (h : ∀ g, (η g : ℂ) = ∏ i, (χ i (g i) : ℂ)) :
    (tensor (fun i => (π i).twist (χ i))).IsIso ((tensor π).twist η) :=
  ⟨.refl ℂ _, fun g x => by rw [tensor_twist_ρ, twist_ρ, h]; rfl⟩

end

variable [Finite ι]

lemma paired_tensor (σ : ∀ i, HilbRep (G i)) (e : ∀ i, π i ≃ₗᵢ[ℂ] σ i)
    (h : ∀ i, (π i).Paired (σ i) (e i)) :
    (tensor π).Paired (tensor σ) (HilbTensor.mapIso e) := by
  let := Fintype.ofFinite ι
  apply paired_of_total (dense_tensorPure π) (dense_tensorPure σ)
  rintro g _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [ρ_tensorPure, ρ_tensorPure]
  simp only [tensorPure, HilbTensor.mapIso_pure, HilbTensor.inner_pure]
  exact Finset.prod_congr rfl (fun i _ => h i _ _ _)

lemma isIso_tensor_conj :
    (tensor (fun i => (π i).conj)).IsIso (tensor π).conj := by
  let := Fintype.ofFinite ι
  let r (i : ι) := (toDual ℂ (π i)).symm
  let e := toDual ℂ (tensor π)
  let f := fun x : ∀ i, (π i).conj => tensorPure π (fun i => r i (x i))
  refine isIso_tensor_of_gram _ _ (e ∘ f) ?_ ?_ ?_
  · intro x y
    change ⟪toDual _ _ (f x), toDual _ _ (f y)⟫_ℂ = _
    rw [inner_toDual_toDual, inner_tensorPure]
    rfl
  · have hd : Dense (Submodule.span ℂ (Set.range f) : Set (tensor π)) :=
      HilbTensor.dense_pure_of_total (fun i => ⇑(r i)) (fun i =>
        (r i).surjective.denseRange.mono Submodule.subset_span)
    rw [Set.range_comp]
    change Dense (Submodule.span ℂ
      (e.toLinearEquiv.toLinearMap '' Set.range f) : Set (tensor π).conj)
    rw [← Submodule.map_span]
    exact e.surjective.denseRange.dense_image e.continuous hd
  · intro g x
    change e (tensorPure π (fun i => r i ((π i).conj.ρ (g i) (x i)))) =
      (tensor π).conj.ρ g (toDual ℂ (tensor π) (tensorPure π (fun i => r i (x i))))
    rw [conj_ρ, ρ_tensorPure]
    refine congrArg e (congrArg (tensorPure π) (funext fun i => ?_))
    apply (toDual ℂ (π i)).injective
    rw [← conj_ρ]
    simp only [r, LinearIsometryEquiv.apply_symm_apply]

-- Package this argument existentially to avoid deep defeq checks on isometries.
section
variable {K : Type*} [Group K] [TopologicalSpace K]

private def Partner (π σ : HilbRep K) : Prop := ∃ e, π.Paired σ e

private lemma iso_unique {π σ π' σ' : HilbRep K} (h : π.IsIso π')
    (he : Partner π σ) (he' : Partner π' σ') : σ.IsIso σ' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨_, he⟩ := he
  obtain ⟨_, he'⟩ := he'
  exact he.iso_unique (he'.pre hf)

private lemma partner_dual [IsTopologicalGroup K] [BaireSpace K] (π : HilbRep K) :
    Partner π.conj π.dual := ⟨_, π.paired_conj_dual⟩

end

private lemma partner_tensor (σ : ∀ i, HilbRep (G i))
    (h : ∀ i, Partner (π i) (σ i)) : Partner (tensor π) (tensor σ) := by
  choose e he using h
  exact ⟨_, paired_tensor π σ e he⟩

lemma isIso_tensor_dual [∀ i, IsTopologicalGroup (G i)] :
    (tensor (fun i => (π i).dual)).IsIso (tensor π).dual :=
  iso_unique (isIso_tensor_conj π)
    (partner_tensor _ _ (fun i => partner_dual (π i))) (partner_dual _)

end OAI.NumberTheory.Langlands.HilbRep
