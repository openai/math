module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

private def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f

private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x

end Algebra

variable {σ : R →+* S}

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)

/-- Five lemma for scalar extension. -/
theorem five (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (sq₃ : ∀ x, g₃ (i₃ x) = i₄ (f₃ x)) (sq₄ : ∀ x, g₄ (i₄ x) = i₅ (f₄ x))
    (u₁ : Exact f₁ f₂) (u₂ : Exact f₂ f₃) (u₃ : Exact f₃ f₄)
    (v₁ : Exact g₁ g₂) (v₂ : Exact g₂ g₃) (v₃ : Exact g₃ g₄)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₄ : IsBC σ i₄) (bc₅ : IsBC σ i₅) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) (f₃.baseChange S) (f₄.baseChange S) g₁ g₂ g₃ g₄
    (extend i₁) (extend i₂) (extend i₃) (extend i₄) (extend i₅)
    (extend_square sq₁) (extend_square sq₂) (extend_square sq₃) (extend_square sq₄)
    (Module.Flat.lTensor_exact S u₁)
    (Module.Flat.lTensor_exact S u₂)
    (Module.Flat.lTensor_exact S u₃) v₁ v₂ v₃
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂) ((iff_extend i₄).mp bc₄)
    ((iff_extend i₅).mp bc₅).1

theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv

theorem of_left_exact (hσ : σ.Flat)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (iu : Injective f₁) (v : Exact g₁ g₂) (iv : Injective g₁)
    (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃) :
    IsBC σ i₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  apply (iff_extend i₁).mpr
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (Module.Flat.lTensor_exact S u) v
    ((iff_extend i₂).mp bc₂) ((iff_extend i₃).mp bc₃).1
    (Module.Flat.lTensor_preserves_injective_linearMap f₁ iu) iv

end

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃)
variable {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}

theorem map_exact_or
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) (bc₃ : IsBC σ i₃)
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (h : Surjective f₂ ∨ σ.Flat) :
    Exact g₁ g₂ := by
  let := σ.toAlgebra
  apply (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend bc₁.linearMap) (extend bc₂.linearMap) (extend bc₃.linearMap)
    (extend_square sq₁) (extend_square sq₂)
    ((iff_extend bc₁.linearMap).mp bc₁).2
    ((iff_extend bc₂.linearMap).mp bc₂)
    ((iff_extend bc₃.linearMap).mp bc₃).1).mp
  rcases h with hs | hσ
  · exact lTensor_exact S u hs
  · have : Module.Flat R S := hσ
    exact Module.Flat.lTensor_exact S u

theorem map_surjective (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Surjective f₁) :
    Surjective g₁ := by
  intro y
  induction y using bc₂.induction with
  | smul s x =>
    obtain ⟨x, rfl⟩ := h x
    exact ⟨s • i₁ x, by rw [map_smul, sq]⟩
  | add _ _ ih jh =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, rfl⟩ := jh
    exact ⟨_, map_add g₁ a b⟩

theorem map_injective (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂)
    (sq : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (h : Injective f₁) (hσ : σ.Flat) :
    Injective g₁ := by
  let := σ.toAlgebra
  have : Module.Flat R S := hσ
  have sq' := extend_square (i₁ := bc₁.linearMap) (i₂ := bc₂.linearMap) (f₁ := f₁)
    (g₁ := g₁) sq
  intro x y hxy
  obtain ⟨x, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 x
  obtain ⟨y, rfl⟩ := ((iff_extend bc₁.linearMap).mp bc₁).2 y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, sq'] at hxy
  apply congrArg
  exact Module.Flat.lTensor_preserves_injective_linearMap f₁ h
    (((iff_extend bc₂.linearMap).mp bc₂).1 hxy)

end

section Basis
variable {ι : Type*} {i : M₁ → N₁}

/-- Transport a basis across scalar extension. -/
def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))

@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp

theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective

theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]

theorem span (h : IsBC σ i) (b : ι → M₁)
    (hb : Submodule.span R (Set.range b) = ⊤) :
    Submodule.span S (Set.range (fun j => i (b j))) = ⊤ := by
  let L := Submodule.span S (Set.range (fun j => i (b j)))
  have : (⊤ : Submodule R M₁) ≤ L.comap h.linearMap := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨j, rfl⟩)
  apply top_unique
  rw [← h.span_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact this (show x ∈ (⊤ : Submodule R M₁) from trivial)

theorem finite [Module.Finite R M₁] (h : IsBC σ i) : Module.Finite S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Finite.equiv H.equiv

theorem flat [Module.Flat R M₁] (h : IsBC σ i) : Module.Flat S N₁ := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  exact Module.Flat.of_linearEquiv H.equiv.symm

theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]

theorem prod {i' : M₂ → N₂} (h : IsBC σ i) (h' : IsBC σ i') :
    IsBC σ (fun x : M₁ × M₂ => (i x.1, i' x.2)) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  have H' : IsBC (algebraMap R S) i' := h'
  apply of_equiv ((prodRight R S S M₁ M₂).trans (H.equiv.prodCongr H'.equiv))
  intro x
  simp

theorem of_subsingleton [Subsingleton M₁] [Subsingleton N₁] (σ : R →+* S) (i : M₁ → N₁) :
    IsBC σ i := by
  let := σ.toAlgebra
  exact of_equiv (LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩)
    (fun _ => Subsingleton.elim _ _)

end Basis

end OAI.NumberTheory.Transcendence.IsBC
