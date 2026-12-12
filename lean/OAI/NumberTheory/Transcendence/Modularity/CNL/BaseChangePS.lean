module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Algebra.FiveLemma
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Power series and finite base change

Tensoring with a finitely presented module commutes with products.
Deduce compatibility of power series with finite (finitely presented)
base change. Apply to absolute domains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function

section
open TensorProduct

variable (R : Type*) [CommRing R] {ι : Type*} (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

private def piL (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :
    ((Fin n → R) ⊗[R] M) ≃ₗ[R] (Fin n → M) :=
  (piLeft R M _).trans (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.lid R M)

private lemma piL_tmul (n : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (r : Fin n → R) (x : M) (j) :
    piL R n M (r ⊗ₜ x) j = r j • x := by simp [piL]

private lemma piRight_fin (n : ℕ) : Bijective (piRightHom R R (Fin n → R) N) := by
  let e : ((i : ι) → Fin n → N i) ≃ (Fin n → (i : ι) → N i) :=
    ⟨fun f j i ↦ f i j, fun f i j ↦ f j i, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let f := LinearEquiv.piCongrRight fun i ↦ piL R n (N i)
  have h : (e ∘ f) ∘ piRightHom R R (Fin n → R) N = piL R n ((i : ι) → N i) := by
    funext z j i
    change piL R n (N i) (piRightHom R R _ N z i) j = _
    induction z with
    | tmul _ _ => simp [piL_tmul]
    | add _ _ h k => simp only [map_add, Pi.add_apply, h, k]
  rw [← (e.bijective.comp f.bijective).of_comp_iff', h]
  exact (piL ..).bijective

private lemma piRight_comm {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') :
    LinearMap.piMap (fun i ↦ f.rTensor (N i)) ∘ₗ piRightHom R R M N =
      piRightHom R R M' N ∘ₗ f.rTensor _ := by
  ext
  simp

lemma bijective_piRightHom (M : Type*) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] : Bijective (piRightHom R R M N) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  have := Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker g hg)
  obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin' R (LinearMap.ker g)
  let f := (LinearMap.ker g).subtype.comp u
  have h : Exact f g := by
    rw [LinearMap.exact_iff, show f = _ from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hu),
      Submodule.range_subtype]
  refine LinearMap.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _
    (piRight_comm R N f) (piRight_comm R N g) (rTensor_exact _ h hg) ?_
    (piRight_fin R N m).2 (piRight_fin R N n) (LinearMap.rTensor_surjective _ hg) ?_
  · intro x
    simp only [funext_iff, Pi.zero_apply, Set.mem_range]
    change (∀ i, g.rTensor (N i) (x i) = 0) ↔ ∃ y : ∀ i, (Fin m → R) ⊗[R] N i, ∀ i, f.rTensor (N i) (y i) = x i
    simp only [rTensor_exact _ h hg _, Set.mem_range]
    exact Classical.skolem
  · intro x
    choose y hy using fun i ↦ LinearMap.rTensor_surjective (N i) hg (x i)
    exact ⟨y, funext hy⟩

end

open MvPowerSeries IsLocalRing
open scoped TensorProduct

section

variable (R σ S A : Type*) [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [Algebra R A]

open Algebra.TensorProduct

/-- Power series base change map. -/
def bcPS : S ⊗[R] MvPowerSeries σ A →ₐ[S] MvPowerSeries σ (S ⊗[R] A) :=
  lift (Algebra.ofId _ _) (mapAlgHom includeRight) fun _ _ ↦ .all _ _

variable {S A σ} in
lemma bcPS_tmul (s : S) (f : MvPowerSeries σ A) :
    bcPS R σ S A (s ⊗ₜ f) =
      C (s ⊗ₜ[R] 1) * map (includeRight : A →ₐ[R] S ⊗[R] A).toRingHom f := by
  rw [bcPS, lift_tmul, Algebra.ofId_apply, MvPowerSeries.algebraMap_apply]
  rfl

lemma bcPS_bijective [Module.FinitePresentation R S] : Bijective (bcPS R σ S A) := by
  have h : ⇑(bcPS R σ S A) = (TensorProduct.piRightHom R R S (fun _ : σ →₀ ℕ ↦ A)) := by
    let g : S ⊗[R] MvPowerSeries σ A →ₗ[R] MvPowerSeries σ (S ⊗[R] A) :=
      TensorProduct.piRightHom R R S (fun _ : σ →₀ ℕ ↦ A)
    change _ = ⇑g
    funext x
    induction x with
    | add _ _ h k => rw [map_add, map_add, h, k]
    | tmul s f =>
      ext d
      rw [bcPS_tmul, coeff_C_mul, coeff_map]
      change (s ⊗ₜ[R] 1) * (1 ⊗ₜ[R] coeff d f) = _
      rw [tmul_mul_tmul, mul_one, one_mul]
      exact (congrFun (TensorProduct.piRightHom_tmul R R S (fun _ : σ →₀ ℕ ↦ A) s f) d).symm
  rw [h]
  exact bijective_piRightHom R (fun _ : σ →₀ ℕ ↦ A) S

variable {R S A} in
/-- Transport coefficients. -/
def mapEquivPS (e : S ≃ₐ[R] A) : MvPowerSeries σ S ≃ₐ[R] MvPowerSeries σ A where
  __ := mapAlgHom e.toAlgHom
  invFun := mapAlgHom e.symm.toAlgHom
  left_inv f := by
    change mapAlgHom e.symm.toAlgHom (mapAlgHom e.toAlgHom f) = _
    ext
    simp [mapAlgHom_apply]
  right_inv f := by
    change mapAlgHom e.toAlgHom (mapAlgHom e.symm.toAlgHom f) = _
    ext
    simp [mapAlgHom_apply]

variable [Module.FinitePresentation R S]

/-- Base change of power series. -/
def tensorPS : S ⊗[R] MvPowerSeries σ R ≃ₐ[S] MvPowerSeries σ S :=
  (AlgEquiv.ofBijective _ (bcPS_bijective R σ S R)).trans
    (mapEquivPS σ (Algebra.TensorProduct.rid R S S))

variable {R σ} in
lemma tensorPS_one_tmul (f) :
    tensorPS R σ S (1 ⊗ₜ f) = map (algebraMap R S) f := by
  change mapAlgHom (Algebra.TensorProduct.rid R S S).toAlgHom (bcPS R σ S R (1 ⊗ₜ f)) = _
  rw [bcPS_tmul, ← Algebra.TensorProduct.one_def, map_one, one_mul, mapAlgHom_apply]
  ext d
  rw [coeff_map, coeff_map, coeff_map]
  exact (rid_tmul S (coeff d f) (1 : S)).trans (by simp [Algebra.smul_def])

variable {R σ}

/-- Base change of a power series presentation. -/
def tensorPSQuot (I : Ideal (MvPowerSeries σ R)) :
    S ⊗[R] (MvPowerSeries σ R ⧸ I) ≃ₐ[S]
      MvPowerSeries σ S ⧸ I.map (map (algebraMap R S)) :=
  (tensorQuotientEquiv (R := R) S _ S I).trans
    (Ideal.quotientEquivAlg _ _ (tensorPS R σ S) <| by
      let f : MvPowerSeries σ R →+* S ⊗[R] MvPowerSeries σ R := includeRight.toRingHom
      have : map (algebraMap R S) = (tensorPS R σ S).toRingEquiv.toRingHom.comp f :=
        RingHom.ext fun x ↦ (tensorPS_one_tmul S x).symm
      rw [this, ← Ideal.map_map]; rfl)

lemma tensorPSQuot_mk (I : Ideal (MvPowerSeries σ R)) (x : MvPowerSeries σ R) :
    tensorPSQuot S I (1 ⊗ₜ Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (map (algebraMap R S) x) := by
  rw [tensorPSQuot, AlgEquiv.trans_apply, tensorQuotientEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk, tensorPS_one_tmul]

end

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

lemma AbsDomain.ps {R : CNL O} (h : R.AbsDomain) (σ : Type) [Finite σ] :
    (R.ps σ).AbsDomain := by
  have := h.domain
  refine ⟨h.strict.ps σ, inferInstanceAs (IsDomain (MvPowerSeries σ R)), ?_, ?_⟩
  · apply (Module.isTorsionFree_iff_algebraMap_injective (A := MvPowerSeries σ R)).mpr
    change Injective (algebraMap O (MvPowerSeries σ R))
    rw [show algebraMap O (MvPowerSeries σ R) = C.comp (algebraMap O R) from
      RingHom.ext fun _ ↦ algebraMap_apply]
    exact C_injective.comp (Module.isTorsionFree_iff_algebraMap_injective.mp h.torsionFree)
  · intro O' _ _ _ _
    have := Module.finitePresentation_of_finite (R := O) (M := O')
    have := h.base_change O'
    exact (bcPS_bijective O σ O' R).1.isDomain _

lemma span_ne_top {σ : Type} {e : MvPowerSeries σ O} (h : e ∈ maximalIdeal (MvPowerSeries σ O)) :
    Ideal.span ({e} : Set (MvPowerSeries σ O)) ≠ ⊤ :=
  fun he ↦ h (Ideal.span_singleton_eq_top.mp he)

variable [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

/-- An absolutely prime, primitive equation defines an absolute domain. -/
theorem absDomain_ps_relation {σ : Type} [Finite σ] (e : MvPowerSeries σ O)
    (he : e ∈ maximalIdeal (MvPowerSeries σ O))
    (hc : ∃ d, IsUnit (coeff d e))
    (hp : ∀ (O' : CNL O) [IsDomain O'] [IsDiscreteValuationRing O']
      [Module.Finite O O'] [Module.IsTorsionFree O O'],
      (Ideal.span {map (algebraMap O O') e}).IsPrime) :
    (((base O).ps σ).quotient _ (span_ne_top he)).AbsDomain := by
  let I := Ideal.span ({e} : Set (MvPowerSeries σ O))
  let A := MvPowerSeries σ O ⧸ I
  have : I.IsPrime := by
    have h := hp (base O)
    change (Ideal.span {map (algebraMap O O) e}).IsPrime at h
    simpa using h
  refine ⟨((strict_base O).ps σ).quotient _ _, inferInstanceAs (IsDomain A), ?_, ?_⟩
  · apply (Module.isTorsionFree_iff_algebraMap_injective (A := A)).mpr
    rw [injective_iff_map_eq_zero, ← RingHom.ker_eq_bot_iff_eq_zero]
    by_contra hn
    obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hk : r ∈ RingHom.ker (algebraMap O A) := by
      rw [eq_maximalIdeal (Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) hn)]
      exact hr.not_isUnit
    rw [RingHom.mem_ker,
      IsScalarTower.algebraMap_apply O (MvPowerSeries σ O) A,
      algebraMap_ps_apply] at hk
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk)
    have hx' := congrArg constantCoeff hx
    rw [constantCoeff_C, map_mul] at hx'
    have ux := isUnit_iff_constantCoeff.mpr ((hr.isUnit_or_isUnit hx').resolve_left
      ((ps_mem_iff e).mp he))
    obtain ⟨y, hy⟩ := ux.dvd_mul_right.mp (dvd_of_eq hx)
    obtain ⟨d, hd⟩ := hc
    rw [hy, coeff_C_mul] at hd
    exact hr.not_isUnit (isUnit_of_mul_isUnit_left hd)
  · intro O' _ _ _ _
    have := Module.finitePresentation_of_finite (R := O) (M := O')
    have : (I.map (map (algebraMap O O'))).IsPrime := by
      rw [Ideal.map_span, Set.image_singleton]
      exact hp O'
    exact (tensorPSQuot O' I).injective.isDomain _

end OAI.NumberTheory.Transcendence.Modularity.CNL
