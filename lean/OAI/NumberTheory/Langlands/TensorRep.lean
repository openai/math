module

public import OAI.NumberTheory.Langlands.TensorTotal
public import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.HilbTensor.TensorRealization
import OAI.Analysis.Langlands.HilbRepGram
import OAI.Analysis.Langlands.StrongConvergenceOnTotalSets
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tensor products: operators and representations
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands

/-!
## Operators on Hilbert tensor products

Transfer the norm estimate from the construction (`TensorRealization`) using the
embedding guaranteed in any Gram realization.
-/

namespace OAI.NumberTheory.Langlands.HilbTensor

open scoped InnerProductSpace

variable {ι : Type} {E F : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

section

variable [Fintype ι] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V]

lemma exists_isometry (f : (∀ i, E i) → V)
    (h : ∀ x y, ⟪f x, f y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) :
    ∃ e : HilbTensor E →ₗᵢ[ℂ] V, ∀ x, e (pure E x) = f x :=
  extend_gram (pure E) f (dense_pure E) (fun x y => by rw [inner_pure, h])

lemma exists_isometryEquiv (f : (∀ i, E i) → V)
    (h : ∀ x y, ⟪f x, f y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range f) : Set V)) :
    ∃ e : HilbTensor E ≃ₗᵢ[ℂ] V, ∀ x, e (pure E x) = f x := by
  obtain ⟨e, he⟩ := exists_isometry f h
  refine ⟨LinearIsometryEquiv.ofSurjective e ?_, he⟩
  have hspan : Submodule.span ℂ (Set.range f) ≤ e.toLinearMap.range := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, he x⟩
  exact fun y => closure_minimal (show _ ⊆ Set.range e from hspan)
    e.isometry.isClosedEmbedding.isClosed_range (hd y)

private lemma map_spec (T : ∀ i, E i →L[ℂ] F i) :
    (∀ x, map T (pure E x) = pure F (fun i => T i (x i))) ∧
    ‖map T‖ ≤ ∏ i, ‖T i‖ := by
  obtain ⟨V, _, _, _, a, W, _, _, _, b, R, ha, hb, hr, hn⟩ :=
    exists_realization T Finset.univ
  obtain ⟨i, hi⟩ := exists_isometry a ha
  obtain ⟨j, hj⟩ := exists_isometry b hb
  let L := j.toContinuousLinearMap.adjoint
  let S := L.comp (R.comp i.toContinuousLinearMap)
  have hs (x) : S (pure E x) = pure F (fun i => T i (x i)) := by
    change L (R (i _)) = _
    rw [hi, hr, ← hj]
    exact DFunLike.congr_fun
      (j.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp j.norm_map) _
  have hm : ∀ x, map T (pure E x) = pure F (fun i => T i (x i)) := by
    have ex : ∃ S : HilbTensor E →L[ℂ] HilbTensor F,
        ∀ x, S (pure E x) = pure F (fun i => T i (x i)) := ⟨S, hs⟩
    exact Classical.epsilon_spec ex
  have he : map T = S := ext_clm E (fun x => (hm x).trans (hs x).symm)
  have hl : ‖L‖ ≤ 1 := by simpa [L] using j.norm_toContinuousLinearMap_le
  refine ⟨hm, ?_⟩
  rw [he]
  exact (L.opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans
      ((R.opNorm_comp_le _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) i.norm_toContinuousLinearMap_le).trans hn)))

lemma norm_map_le (T : ∀ i, E i →L[ℂ] F i) : ‖map T‖ ≤ ∏ i, ‖T i‖ := (map_spec T).2

end

variable [Finite ι]

lemma map_pure (T : ∀ i, E i →L[ℂ] F i) (x) :
    map T (pure E x) = pure F (fun i => T i (x i)) := by
  let := Fintype.ofFinite ι
  exact (map_spec T).1 x

lemma map_comp {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (S : ∀ i, F i →L[ℂ] V i) (T : ∀ i, E i →L[ℂ] F i) :
    map (fun i => (S i).comp (T i)) = (map S).comp (map T) :=
  ext_clm E (by intro x; simp only [ContinuousLinearMap.comp_apply, map_pure])

variable (E) in
lemma map_id : map (fun i => ContinuousLinearMap.id ℂ (E i)) = .id ℂ (HilbTensor E) :=
  ext_clm E (by intro x; rw [map_pure]; rfl)

lemma denseRange_map (T : ∀ i, E i →L[ℂ] F i) (h : ∀ i, DenseRange (T i)) :
    DenseRange (map T) := by
  change Dense ((map T).range : Set (HilbTensor F))
  refine dense_of_pure_subset (fun i => Set.range (T i))
    (fun i => (h i).mono Submodule.subset_span) ?_
  intro x hx
  choose y hy using hx
  exact ⟨_, (map_pure T y).trans (congrArg (pure F) (funext hy))⟩

lemma norm_map_apply (T : ∀ i, E i →L[ℂ] F i) (h : ∀ i x, ‖T i x‖ = ‖x‖)
    (x : HilbTensor E) :
    ‖map T x‖ = ‖x‖ := by
  let := Fintype.ofFinite ι
  let t (i : ι) : E i →ₗᵢ[ℂ] F i := ⟨(T i).toLinearMap, h i⟩
  obtain ⟨e, he⟩ := exists_isometry (fun y => pure F (fun i => t i (y i)))
    (fun _ _ => by simp only [inner_pure, LinearIsometry.inner_map_map])
  have heq : map T = e.toContinuousLinearMap :=
    ext_clm E (fun y => (map_pure T y).trans (he y).symm)
  rw [heq]
  exact e.norm_map x

end OAI.NumberTheory.Langlands.HilbTensor

/-!
## Bounded strong convergence of tensor products
-/

namespace OAI.NumberTheory.Langlands.HilbTensor

open Filter Topology

variable {ι : Type} [Finite ι] {E F : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

lemma tendsto_map {α : Type*} {l : Filter α} {T : α → ∀ i, E i →L[ℂ] F i}
    {S : ∀ i, E i →L[ℂ] F i}
    (hb : ∀ i, ∃ C, ∀ᶠ a in l, ‖T a i‖ ≤ C)
    (h : ∀ i y, Tendsto (fun a => T a i y) l (𝓝 (S i y)))
    (x : HilbTensor E) :
    Tendsto (fun a => map (T a) x) l (𝓝 (map S x)) := by
  let := Fintype.ofFinite ι
  choose C hC using hb
  have hbound : ∀ᶠ a in l, ‖map (T a)‖ ≤ ∏ i, C i := by
    filter_upwards [eventually_all.mpr hC] with a ha
    exact (norm_map_le _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i))
  refine tendsto_clm_of_total hbound (dense_pure E) ?_ x
  rintro _ ⟨y, rfl⟩
  simp_rw [map_pure]
  exact ((pure F).cont.tendsto _).comp
    (tendsto_pi_nhds.mpr (fun i => h i (y i)))

end OAI.NumberTheory.Langlands.HilbTensor

/-!
## Tensor products of Hilbert representations
-/

namespace OAI.NumberTheory.Langlands.HilbRep

open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (π : ∀ i, HilbRep (G i))

local notation "E" => (fun i => V (π i))

lemma dense_tensorPure [Finite ι] :
    Dense (Submodule.span ℂ (Set.range (tensorPure π)) : Set (tensor π)) :=
  HilbTensor.dense_pure _

lemma inner_tensorPure [Fintype ι] (x y : ∀ i, π i) :
    ⟪tensorPure π x, tensorPure π y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ :=
  HilbTensor.inner_pure _ x y

lemma norm_tensorPure [Fintype ι] (x : ∀ i, π i) :
    ‖tensorPure π x‖ = ∏ i, ‖x i‖ :=
  HilbTensor.norm_pure _ x

variable [∀ i, WeaklyLocallyCompactSpace (G i)]

section
variable [Finite ι]

lemma good_tensorAction : (tensorAction π).Good := by
  let T : (∀ i, G i) → HilbTensor E →L[ℂ] HilbTensor E :=
    fun g => HilbTensor.map (fun i => (π i).ρ (g i))
  have h (g) (x) : T g (tensorPure π x) =
      tensorPure π (fun i => (π i).ρ (g i) (x i)) := HilbTensor.map_pure _ x
  have h1 : T 1 = 1 := by
    refine HilbTensor.ext_clm E (fun x => ?_)
    change T 1 (tensorPure π x) = tensorPure π x
    simp only [h, Pi.one_apply, ρ_one]
  have hm (g k) : T (g*k) = T g * T k := by
    refine HilbTensor.ext_clm E (fun x => ?_)
    change T _ (tensorPure π x) = T _ (T _ (tensorPure π x))
    simp only [h, Pi.mul_apply, ρ_mul]
  have hc (x) : Continuous (fun g => T g x) := by
    refine continuous_iff_continuousAt.mpr fun g => HilbTensor.tendsto_map ?_ ?_ x
    · intro i
      obtain ⟨C, hC⟩ := (π i).eventually_bounded (g i)
      exact ⟨C, ((continuous_apply i).tendsto g).eventually hC⟩
    · exact fun i y => (((π i).continuous_ρ y).comp (continuous_apply i)).tendsto g
  exact tensorAction_good π ⟨⟨⟨⟨T, h1⟩, hm⟩, hc⟩, h⟩

lemma ρ_tensorPure (g) (x) :
    (tensor π).ρ g (tensorPure π x) = tensorPure π (fun i => (π i).ρ (g i) (x i)) :=
  good_tensorAction π g x

lemma tensor_ρ (g) :
    (tensor π).ρ g = HilbTensor.map (fun i => (π i).ρ (g i)) :=
  HilbTensor.ext_clm E (fun x => (ρ_tensorPure π g x).trans (HilbTensor.map_pure _ x).symm)

lemma unitary_tensor (h : ∀ i, (π i).Unitary) : (tensor π).Unitary := by
  intro g x
  rw [tensor_ρ]
  exact HilbTensor.norm_map_apply _ (fun i => h i (g i)) x

lemma intertwines_tensor_iff (σ : HilbRep (∀ i, G i)) (L : tensor π →L[ℂ] σ) :
    (tensor π).Intertwines σ L ↔ ∀ g x,
      L (tensorPure π (fun i => (π i).ρ (g i) (x i))) = σ.ρ g (L (tensorPure π x)) := by
  constructor
  · intro h g x; rw [← h, ρ_tensorPure]
  · intro h g
    have he : L.comp ((tensor π).ρ g) = (σ.ρ g).comp L :=
      HilbTensor.ext_clm E fun x => by
        change L ((tensor π).ρ g (tensorPure π x)) = _
        rw [ρ_tensorPure]
        exact h g x
    exact DFunLike.congr_fun he

lemma intertwines_tensor (σ : ∀ i, HilbRep (G i))
    (L : ∀ i, π i →L[ℂ] σ i) (h : ∀ i, (π i).Intertwines (σ i) (L i)) :
    (tensor π).Intertwines (tensor σ) (HilbTensor.map L) := by
  apply (intertwines_tensor_iff π _ _).mpr
  intro g x
  rw [tensor_ρ]
  simp only [tensorPure, HilbTensor.map_pure]
  exact congrArg _ (funext fun i => h i _ _)

end

variable [Fintype ι]

/-- A criterion for being the tensor representation by exhibiting the pure vectors. -/
lemma exists_tensor_iso (σ : HilbRep (∀ i, G i)) (f : (∀ i, π i) → σ)
    (hi : ∀ x y, ⟪f x, f y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range f) : Set σ))
    (he : ∀ (g : ∀ i, G i) x, f (fun i => (π i).ρ (g i) (x i)) = σ.ρ g (f x)) :
    ∃ e : tensor π ≃ₗᵢ[ℂ] σ,
      (tensor π).Intertwines σ e ∧ ∀ x, e (tensorPure π x) = f x := by
  obtain ⟨e, he'⟩ := HilbTensor.exists_isometryEquiv f hi hd
  refine ⟨e, (intertwines_tensor_iff π σ e.toLinearIsometry.toContinuousLinearMap).mpr ?_, he'⟩
  intro g x
  exact (he' _).trans ((he g x).trans (congrArg (σ.ρ g) (he' x).symm))

lemma isIso_tensor_of_gram (σ : HilbRep (∀ i, G i)) (f : (∀ i, π i) → σ)
    (hi : ∀ x y, ⟪f x, f y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hd : Dense (Submodule.span ℂ (Set.range f) : Set σ))
    (he : ∀ (g : ∀ i, G i) x, f (fun i => (π i).ρ (g i) (x i)) = σ.ρ g (f x)) :
    (tensor π).IsIso σ := by
  obtain ⟨e, h, -⟩ := exists_tensor_iso π σ f hi hd he
  exact ⟨e, h⟩

end OAI.NumberTheory.Langlands.HilbRep

/-!
## Tensor products of isomorphisms
-/

namespace OAI.NumberTheory.Langlands

variable {ι : Type} [Finite ι]

namespace HilbTensor

variable {E F : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

lemma map_leftInverse (S : ∀ i, F i →L[ℂ] E i) (T : ∀ i, E i →L[ℂ] F i)
    (h : ∀ i, Function.LeftInverse (S i) (T i)) :
    Function.LeftInverse (map S) (map T) := by
  have he : (map S).comp (map T) = .id ℂ _ := by
    rw [← map_comp, ← map_id]
    exact congrArg map (funext fun i => ContinuousLinearMap.ext (h i))
  exact DFunLike.congr_fun he

variable (e : ∀ i, E i ≃ₗᵢ[ℂ] F i)

/-- Tensor product of isometries. -/
def mapIso : HilbTensor E ≃ₗᵢ[ℂ] HilbTensor F where
  __ := map (fun i => (e i).toLinearIsometry.toContinuousLinearMap)
  invFun := map (fun i => (e i).symm.toLinearIsometry.toContinuousLinearMap)
  left_inv := map_leftInverse _ _ (fun i => (e i).symm_apply_apply)
  right_inv := map_leftInverse _ _ (fun i => (e i).apply_symm_apply)
  norm_map' := norm_map_apply _ (fun i => (e i).norm_map)

lemma mapIso_pure (x) : mapIso e (pure E x) = pure F (fun i => e i (x i)) :=
  map_pure (fun i => (e i).toLinearIsometry.toContinuousLinearMap) x

end HilbTensor

namespace HilbRep

variable {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, WeaklyLocallyCompactSpace (G i)]
  (π σ : ∀ i, HilbRep (G i))

lemma intertwines_tensorIso (e : ∀ i, π i ≃ₗᵢ[ℂ] σ i)
    (h : ∀ i, (π i).Intertwines (σ i) (e i)) :
    (tensor π).Intertwines (tensor σ) (HilbTensor.mapIso e) :=
  intertwines_tensor π σ (fun i => (e i).toLinearIsometry.toContinuousLinearMap) h

lemma isIso_tensor (h : ∀ i, (π i).IsIso (σ i)) :
    (tensor π).IsIso (tensor σ) := by
  choose e he using h
  exact ⟨HilbTensor.mapIso e, intertwines_tensorIso π σ e he⟩

end HilbRep

end OAI.NumberTheory.Langlands

/-!
## Associativity and symmetry of tensor products

The group homomorphism is a parameter with specified formula; the user is free
to choose the most convenient one.
-/

namespace OAI.NumberTheory.Langlands.HilbRep

open scoped InnerProductSpace

variable {ι : Type}

section Curry

variable [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
  {G : ∀ i, κ i → Type*}
  [∀ i j, Group (G i j)] [∀ i j, TopologicalSpace (G i j)]
  [∀ i j, WeaklyLocallyCompactSpace (G i j)]
  (π : ∀ i j, HilbRep (G i j))
  (φ : (∀ p : Sigma κ, G p.1 p.2) →* (∀ i j, G i j)) (hc : Continuous φ)

local notation "fam" => (fun p : Sigma κ => π (Sigma.fst p) (Sigma.snd p))
local notation "fam'" => (fun i => tensor (π i))

lemma exists_tensor_iso_curry (hφ : ∀ g i j, φ g i j = g ⟨i, j⟩) :
    ∃ e : tensor fam ≃ₗᵢ[ℂ] tensor fam',
      (tensor fam).Intertwines ((tensor fam').comp φ hc) e ∧
      ∀ x, e (tensorPure fam x) =
        tensorPure fam' (fun i => tensorPure (π i) (fun j => x ⟨i, j⟩)) := by
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (κ i)
  let f (x : ∀ i j, π i j) := tensorPure fam' (fun i => tensorPure (π i) (x i))
  let c := fun (x : ∀ p, fam p) i j => x ⟨i, j⟩
  refine exists_tensor_iso fam ((tensor fam').comp φ hc) (f ∘ c) ?_ ?_ ?_
  · intro x y
    rw [Fintype.prod_sigma]
    exact (inner_tensorPure _ _ _).trans
      (Finset.prod_congr rfl fun i _ => inner_tensorPure (π i) _ _)
  · have h : Function.Surjective c := fun y => ⟨fun p => y p.1 p.2, rfl⟩
    rw [h.range_comp f]
    exact HilbTensor.dense_pure_of_total (fun i => tensorPure (π i))
      (fun i => dense_tensorPure (π i))
  · intro g x
    change f (fun i j => (π i j).ρ (g ⟨i, j⟩) (x ⟨i, j⟩)) = (tensor fam').ρ (φ g) (f (c x))
    unfold f
    rw [ρ_tensorPure]
    refine congrArg _ (funext fun i => ?_)
    rw [ρ_tensorPure]
    simp only [c, hφ]

lemma isIso_tensor_curry (hφ : ∀ g i j, φ g i j = g ⟨i, j⟩) :
    (tensor fam).IsIso ((tensor fam').comp φ hc) := by
  obtain ⟨e, he, -⟩ := exists_tensor_iso_curry π φ hc hφ
  exact ⟨e, he⟩

end Curry

variable {G : ι → Type*}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, WeaklyLocallyCompactSpace (G i)]
  (π : ∀ i, HilbRep (G i))

section Reindex
variable [Finite ι] {κ : Type} (e : κ ≃ ι)
  (φ : (∀ i, G i) →* (∀ j, G (e j))) (hc : Continuous φ)

local notation "fam" => (fun j => π (e j))

lemma exists_tensor_iso_reindex (hφ : ∀ g j, φ g j = g (e j)) :
    ∃ L : tensor π ≃ₗᵢ[ℂ] tensor fam,
      (tensor π).Intertwines ((tensor fam).comp φ hc) L ∧
      ∀ x, L (tensorPure π x) = tensorPure fam (fun j => x (e j)) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofEquiv ι e.symm
  let r := (e.piCongrLeft (fun i => V (π i))).symm
  refine exists_tensor_iso π ((tensor fam).comp φ hc) (tensorPure fam ∘ r) ?_ ?_ ?_
  · exact fun x y => (inner_tensorPure fam _ _).trans (e.prod_comp (fun i => ⟪x i, y i⟫_ℂ))
  · rw [r.surjective.range_comp]
    exact dense_tensorPure fam
  · intro g x
    change tensorPure fam (fun j => (π (e j)).ρ (g (e j)) (x (e j))) =
      (tensor fam).ρ (φ g) (tensorPure fam (fun j => x (e j)))
    rw [ρ_tensorPure]
    simp only [hφ]

lemma isIso_tensor_reindex (hφ : ∀ g j, φ g j = g (e j)) :
    (tensor π).IsIso ((tensor fam).comp φ hc) := by
  obtain ⟨L, h, -⟩ := exists_tensor_iso_reindex π e φ hc hφ
  exact ⟨L, h⟩

end Reindex

lemma isIso_tensor_singleton [Subsingleton ι] (i : ι) :
    (tensor π).IsIso ((π i).comp (Pi.evalMonoidHom G i) (continuous_apply i)) := by
  let := Fintype.ofFinite ι
  refine isIso_tensor_of_gram π _ (fun x => x i) ?_ ?_ (fun _ _ => rfl)
  · exact fun x y => (Fintype.prod_subsingleton (fun j => ⟪x j, y j⟫_ℂ) i).symm
  · have h : Function.Surjective (fun x : ∀ i, π i => x i) :=
      Function.surjective_eval (β := fun i => π i) i
    exact h.denseRange.mono Submodule.subset_span

lemma isIso_tensor_empty [IsEmpty ι] : (tensor π).IsIso (trivial (∀ i, G i)) := by
  let := Fintype.ofFinite ι
  refine isIso_tensor_of_gram π _ (fun _ => (1 : ℂ)) ?_ ?_ (fun _ _ => rfl)
  · intro x y
    change ⟪(1 : ℂ), 1⟫_ℂ = _
    simp
  · refine fun z => subset_closure ?_
    change (z : ℂ) ∈ Submodule.span ℂ _
    rw [← mul_one z]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨0, rfl⟩)

end OAI.NumberTheory.Langlands.HilbRep
