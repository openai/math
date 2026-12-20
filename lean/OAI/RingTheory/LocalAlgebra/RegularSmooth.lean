module

public import OAI.RingTheory.LocalAlgebra.Regular
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Smooth.Field

/-!
# Regularity and formal smoothness

We prove their equivalence for essentially finite type local rings over a perfect
field. We present such a ring as a quotient of a localized polynomial ring and
compare the Jacobian criterion with the quotient regularity criterion, both applied
to this presentation and to its composition with the residue map.
-/

public section

open Function IsLocalRing TensorProduct KaehlerDifferential

namespace OAI.RingTheory.LocalAlgebra

variable {K R P : Type*}
variable [Field K]
variable [CommRing R] [IsLocalRing R] [Algebra K R]
variable [CommRing P] [IsLocalRing P]

section

private lemma tensor_ideal_zero (I : Ideal P) (x : I) :
    (1 : ResidueField P) ⊗ₜ[P] x = 0 ↔ (x : P) ∈ maximalIdeal P * I := by
  have he : (maximalIdeal P • (⊤ : Submodule P I)).map I.subtype = maximalIdeal P * I := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top, smul_eq_mul]
  change (1 : P ⧸ maximalIdeal P) ⊗ₜ[P] x = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul I (maximalIdeal P)).map_eq_zero_iff,
    quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero, ← he]
  refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
  rintro ⟨y, hy, e⟩
  exact (Subtype.ext e : y = x) ▸ hy

section

variable [Algebra K P] [Algebra.EssFiniteType K P] [Algebra.FormallySmooth K P]

variable (K) in
/-- For a local presentation by a smooth ring, a Jacobian criterion using
vanishing of individual differentials. -/
lemma formallySmooth_quotient_iff_differential [Algebra P R] [IsScalarTower K P R]
    (h : Surjective (algebraMap P R)) :
    Algebra.FormallySmooth K R ↔
    ∀ x ∈ RingHom.ker (algebraMap P R),
      ((1 : ResidueField P) ⊗ₜ[P] D K P x = 0 ↔
        x ∈ maximalIdeal P * RingHom.ker (algebraMap P R)) := by
  have : Module.Free P Ω[P⁄K] := Module.free_of_flat_of_isLocalRing
  have := Algebra.EssFiniteType.isNoetherianRing K P
  have hk : RingHom.ker (algebraMap P R) ≤ RingHom.ker (residue P) :=
    (le_maximalIdeal (RingHom.ker_ne_top _)).trans ker_residue.ge
  let := ((algebraMap P R).liftOfSurjective h ⟨residue P, hk⟩).toAlgebra
  have : IsScalarTower P R (ResidueField P) :=
    IsScalarTower.of_algebraMap_eq' ((algebraMap P R).liftOfSurjective_comp h
      ⟨residue P, hk⟩).symm
  have hm : maximalIdeal R ≤ RingHom.ker (algebraMap R (ResidueField P)) := by
    rw [← map_maximalIdeal_of_surjective _ h, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
    exact (residue_eq_zero_iff x).mpr hx
  rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange _ _ h
    (IsNoetherian.noetherian _) hm]
  constructor
  · intro inj x hx
    have hi := inj.eq_iff (a := (1 : ResidueField P) ⊗ₜ[P] ⟨x, hx⟩) (b := 0)
    rw [map_zero, cotangentComplexBaseChange_tmul, kerToTensor_apply, one_smul,
      tensor_ideal_zero] at hi
    exact hi
  · intro hv
    rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨x, rfl⟩ := mk_surjective P _ (ResidueField P) residue_surjective z
    rw [mk_apply, cotangentComplexBaseChange_tmul, kerToTensor_apply, one_smul,
      tensor_ideal_zero]
    exact (hv _ x.2).mp

variable [PerfectField K]

variable (K) in
lemma differential_zero_iff_mem_sq {x : P} (hx : x ∈ maximalIdeal P) :
    (1 : ResidueField P) ⊗ₜ[P] D K P x = 0 ↔ x ∈ maximalIdeal P ^ 2 := by
  have h : Surjective (algebraMap P (ResidueField P)) := residue_surjective
  have := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom K P (ResidueField P)) h
  have := (formallySmooth_quotient_iff_differential K h).mp inferInstance
  have e : RingHom.ker (algebraMap P (ResidueField P)) = maximalIdeal P := ker_residue
  rw [e] at this
  rw [pow_two]
  exact this x hx

variable (K) in
lemma formallySmooth_quotient_iff_ker_inf_sq_le [Algebra P R] [IsScalarTower K P R]
    (h : Surjective (algebraMap P R)) :
    Algebra.FormallySmooth K R ↔
      RingHom.ker (algebraMap P R) ⊓ maximalIdeal P ^ 2 ≤
        maximalIdeal P * RingHom.ker (algebraMap P R) := by
  have hk : RingHom.ker (algebraMap P R) ≤ maximalIdeal P :=
    le_maximalIdeal (RingHom.ker_ne_top _)
  rw [formallySmooth_quotient_iff_differential K h]
  constructor
  · exact fun hv _ hx =>
      (hv _ hx.1).mp ((differential_zero_iff_mem_sq K (hk hx.1)).mpr hx.2)
  · intro h' x hx
    rw [differential_zero_iff_mem_sq K (hk hx)]
    refine ⟨fun hm => h' ⟨hx, hm⟩, ?_⟩
    rw [pow_two]
    exact fun hx' => Ideal.mul_mono_right hk hx'

end

/-- An essentially finite type local ring admits a presentation by a
polynomial ring localized at a prime. -/
lemma exists_localizedPolynomial_presentation (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [Algebra.EssFiniteType A B] :
    ∃ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) A)) (_ : p.IsPrime)
      (g : Localization.AtPrime p →ₐ[A] B), Surjective g := by
  obtain ⟨S, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra A B).mp inferInstance
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A S)
  let f' := S.val.comp f
  let p := (maximalIdeal B).comap f'
  have : p.IsPrime := inferInstance
  have hp (x) : x ∈ p.primeCompl ↔ IsUnit (f' x) := not_not
  let g : Localization.AtPrime p →ₐ[A] B := IsLocalization.liftAlgHom
    (f := f') (M := p.primeCompl) (fun x => (hp x).mp x.2)
  refine ⟨n, p, this, g, ?_⟩
  intro b
  obtain ⟨⟨a, d, hd⟩, e⟩ := IsLocalization.surj M b
  obtain ⟨a, rfl⟩ := hf a
  obtain ⟨d, rfl⟩ := hf d
  have hd' : d ∈ p.primeCompl := (hp d).mpr (IsLocalization.map_units B (M := M) ⟨f d, hd⟩)
  refine ⟨IsLocalization.mk' (M := p.primeCompl) _ a ⟨d, hd'⟩, ?_⟩
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_mk'_spec, mul_comm]
  exact e.symm

end

variable (K R) in
/-- For essentially finite type local rings over a perfect field, regularity
and formal smoothness are equivalent. -/
theorem regular_iff_formallySmooth [PerfectField K] [Algebra.EssFiniteType K R] :
    IsRegularLocalRing R ↔ Algebra.FormallySmooth K R := by
  obtain ⟨n, p, _, g, hg⟩ := exists_localizedPolynomial_presentation K R
  let S := MvPolynomial (Fin n) K
  let A := Localization.AtPrime p
  let : Algebra A R := g.toAlgebra
  have : IsScalarTower K A R := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : Algebra.FormallySmooth S A := .of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth K A := .comp _ S _
  change Surjective (algebraMap A R) at hg
  rw [regular_quotient_iff_ker_inf_sq_le _ hg, formallySmooth_quotient_iff_ker_inf_sq_le K hg]

end OAI.RingTheory.LocalAlgebra
