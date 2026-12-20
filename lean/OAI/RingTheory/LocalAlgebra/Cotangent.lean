module

public import OAI.RingTheory.LocalAlgebra.Regular
public import OAI.RingTheory.AbsoluteDerivation.Evaluation
public import Mathlib.RingTheory.Smooth.Field

/-!
# Cotangent space and derivations

Let `R` be a local algebra over a field `k` with formally smooth residue field `κ`
and `f : R → K` a local homomorphism to another field. Every `K`-valued linear functional
on the cotangent space arises by restricting an absolute derivation along `f`.
This gives a differential criterion for partial parameters and splits the dimension
of the derivation space into the embedding dimension and the dimension contributed by `κ`.
-/

public section

open Function IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

variable {ι A R K : Type*} [CommRing A] [CommRing R] [Field K]

section

open KaehlerDifferential TensorProduct

variable (A) in
/-- A cotangent retraction obtained by splitting a square-zero extension. -/
lemma exists_cotangent_retraction
    {S : Type*} [CommRing S] [Algebra A R] [Algebra A S] [Algebra R S]
    [IsScalarTower A R S] [Algebra.FormallySmooth A S]
    (h : Surjective (algebraMap R S)) {I : Ideal R}
    (he : RingHom.ker (algebraMap R S) = I) :
    ∃ l : Ω[R⁄A] →ₗ[R] I.Cotangent, ∀ x : I, l (D A R x) = I.toCotangent x := by
  subst I
  let f := IsScalarTower.toAlgHom A R S
  have h₁ : Surjective f.kerSquareLift := by
    intro y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, rfl⟩
  have h₂ : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := A) h).symm
    ⟨_, Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id A S)
      f.kerSquareLift h₁ ⟨_, h₂⟩⟩
  refine ⟨l ∘ₗ TensorProduct.mk R S Ω[R⁄A] 1, fun x => ?_⟩
  rw [LinearMap.comp_apply, TensorProduct.mk_apply, ← kerCotangentToTensor_toCotangent,
    ← LinearMap.comp_apply, hl, LinearMap.id_apply]

end

open Module KaehlerDifferential

variable [IsLocalRing R] {x : ι → R}

variable (A) in
lemma surjective_evals_of_partialParameters [Algebra A R]
    [Algebra.FormallySmooth A (ResidueField R)]
    (hx : PartialParameters x) (f : R →+* K) [IsLocalHom f] :
    Surjective (AbsoluteDerivation.evals f x) := by
  intro v
  let := f.toAlgebra
  let := (ResidueField.lift f).toAlgebra
  have : IsScalarTower R (ResidueField R) K :=
    .of_algebraMap_eq' (ResidueField.lift_comp_residue f).symm
  let b := Basis.span hx.linearIndependent
  obtain ⟨g, hg⟩ := (b.constr (ResidueField R) v).exists_extend
  obtain ⟨l, hl⟩ := exists_cotangent_retraction A
    (show Surjective (algebraMap R (ResidueField R)) from residue_surjective) ker_residue
  let L := (g.restrictScalars R).comp l
  refine ⟨⟨fun r => L (D A R r), fun _ _ => by rw [map_add, map_add], ?_⟩, ?_⟩
  · intro a c
    rw [Derivation.leibniz, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_comm _ (f c)]
    rfl
  · ext i
    change g (l (D A R (⟨x i, hx.mem i⟩ : maximalIdeal R))) = v i
    rw [hl, ← b.constr_basis (ResidueField R) v i, ← hg,
      LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply]

lemma apply_eq_zero_iff_mem_maximalIdeal (f : R →+* K) [IsLocalHom f] (a : R) :
    f a = 0 ↔ a ∈ maximalIdeal R := by
  change _ ↔ ¬ IsUnit a
  simpa [isUnit_iff_ne_zero] using
    (not_congr (isUnit_map_iff (f := f) (a := a)))

lemma absoluteDerivation_eq_zero_of_mem_sq {f : R →+* K} [IsLocalHom f] (D : AbsoluteDerivation f)
    {a : R} (ha : a ∈ maximalIdeal R ^ 2) : D a = 0 := by
  rw [pow_two] at ha
  refine Submodule.smul_induction_on ha (fun b hb c hc => ?_) ?_
  · rw [smul_eq_mul, D.leibniz, (apply_eq_zero_iff_mem_maximalIdeal f b).mpr hb,
      (apply_eq_zero_iff_mem_maximalIdeal f c).mpr hc, zero_mul, mul_zero, zero_add]
  · intro b c hb hc
    rw [map_add, hb, hc, add_zero]

lemma partialParameters_of_surjective_evals {f : R →+* K} [IsLocalHom f]
    (hx : ∀ i, x i ∈ maximalIdeal R) (hs : Surjective (AbsoluteDerivation.evals f x)) :
    PartialParameters x := by
  classical
  refine PartialParameters.of_coeff_mem hx ?_
  intro s c h i hi
  obtain ⟨D, hD⟩ := hs (fun j => if j = i then 1 else 0)
  have he (j) : D (c j * x j) = if j = i then f (c j) else 0 := by
    rw [D.leibniz, (show D (x j) = _ from congrFun hD j),
      (apply_eq_zero_iff_mem_maximalIdeal f _).mpr (hx j)]
    simp
  apply (apply_eq_zero_iff_mem_maximalIdeal f _).mp
  simpa [he, hi] using absoluteDerivation_eq_zero_of_mem_sq D h

/-- Differential criterion for a partial system of parameters. -/
theorem partialParameters_iff_surjective_evals
    (k : Type*) [Field k] [PerfectField k] [Algebra k R] [Algebra.EssFiniteType k R]
    (f : R →+* K) [IsLocalHom f] (hx : ∀ i, x i ∈ maximalIdeal R) :
    PartialParameters x ↔ Surjective (AbsoluteDerivation.evals f x) := by
  have := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom k R (ResidueField R)) residue_surjective
  exact ⟨fun h => surjective_evals_of_partialParameters k h f,
    partialParameters_of_surjective_evals hx⟩

omit [IsLocalRing R] in
lemma finrank_absoluteDerivation_comp_of_surjective [_root_.Finite ι] (f : A →+* K) (g : R →+* A)
    [Module.Finite K (AbsoluteDerivation (f.comp g))]
    (hg : Surjective g) (hx : Surjective (AbsoluteDerivation.evals (f.comp g) x))
    (he : Ideal.span (Set.range x) = RingHom.ker g) :
    finrank K (AbsoluteDerivation (f.comp g)) = Nat.card ι + finrank K (AbsoluteDerivation f) := by
  let := Fintype.ofFinite ι
  let d := AbsoluteDerivation.evals (f.comp g) x
  have heq : d.ker = (AbsoluteDerivation.precomp f g).range := by
    ext D
    rw [LinearMap.mem_ker, AbsoluteDerivation.mem_range_precomp_of_span_ker f g hg _ he,
      funext_iff, Set.forall_mem_range]
    rfl
  rw [← d.finrank_range_add_finrank_ker, heq, LinearMap.finrank_range_of_inj
    (AbsoluteDerivation.precomp_injective_of_surjective f g hg), d.range_eq_top_of_surjective hx,
    finrank_top, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Tangent space dimension at a local homomorphism to a field. -/
theorem finrank_absoluteDerivation_eq_embeddingDim_add (k : Type*) [Field k] [PerfectField k] [Algebra k R]
    [Algebra.EssFiniteType k R] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : R →+* K) [IsLocalHom f] :
    finrank K (AbsoluteDerivation f) =
      embeddingDim R + finrank K (AbsoluteDerivation (ResidueField.lift f)) := by
  have := Algebra.EssFiniteType.isNoetherianRing k R
  obtain ⟨x, hx, he⟩ := exists_partialParameters_span_maximalIdeal R
  let g := ResidueField.lift f
  have eq : g.comp (residue R) = f := ResidueField.lift_comp_residue f
  have := AbsoluteDerivation.finite_of_essFiniteType (g.comp (residue R)) k p
  have hs : Surjective (AbsoluteDerivation.evals (g.comp (residue R)) x) := by
    rw [eq]
    exact (partialParameters_iff_surjective_evals k f hx.mem).mp hx
  have hr := finrank_absoluteDerivation_comp_of_surjective
    g (residue R) residue_surjective hs (he.trans ker_residue.symm)
  rw [eq, Nat.card_fin] at hr
  exact hr

end OAI.RingTheory.LocalAlgebra
