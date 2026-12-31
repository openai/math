module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.HasRank.Away
import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv

/-! # Fiberwise rank criterion over reduced rings -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open Module Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def FiberRank (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∀ q : PrimeSpectrum R, HasRank q.asIdeal.ResidueField
    (TensorProduct R q.asIdeal.ResidueField M) n

private lemma cover [Module.Finite R M] (h : FiberRank R M n) (p : PrimeSpectrum R) :
    ∃ s ∉ p.asIdeal, ∃ v : Fin n → M, ∀ x : M, s • x ∈ span R (Set.range v) := by
  obtain ⟨m, _, hm⟩ := Ideal.exists_le_maximal _ p.isPrime.ne_top
  let t : PrimeSpectrum R := ⟨m, inferInstance⟩
  let K := m.ResidueField
  let b := finBasisOfFinrankEq K _ (h t).finrank
  choose v hv using fun i => (isBC_extendSL R K M).surjective_of_ringHom
    m.algebraMap_residueField_surjective (b i)
  let N := span R (Set.range v)
  have z : N.mkQ.baseChange K = 0 := by
    apply b.ext
    intro i
    have : N.mkQ (v i) = 0 := (Quotient.mk_eq_zero _).mpr (subset_span (Set.mem_range_self i))
    rw [← hv, extendSL_apply, LinearMap.baseChange_tmul, this,
      TensorProduct.tmul_zero, LinearMap.zero_apply]
  have no : t ∉ support R (M ⧸ N) := by
    rw [mem_support_iff_nontrivial_residueField_tensorProduct]
    rintro ⟨x, y, n⟩
    have sur := LinearMap.baseChange_surjective K N.mkQ_surjective
    rw [z] at sur
    exact n ((sur x).choose_spec.symm.trans (sur y).choose_spec)
  rw [support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at no
  obtain ⟨s, hs, ns⟩ := no
  exact ⟨s, fun a => ns (hm a), v, fun x =>
    (Quotient.mk_eq_zero N).mp (Module.mem_annihilator.mp hs (N.mkQ x))⟩

private lemma span_unit {s : R} {v : Fin n → M}
    (hv : ∀ x : M, s • x ∈ span R (Set.range v))
    (S : Type) [CommRing S] [Algebra R S] (hu : IsUnit (algebraMap R S s)) :
    span S (Set.range (fun i => extendSL R S M (v i))) = ⊤ := by
  let W := span S (Set.range (fun i => extendSL R S M (v i)))
  refine eq_top_iff.mpr fun z _ => (isBC_extendSL R S M).inductionOn z (motive := (· ∈ W))
    (fun x => ?_) (fun _ _ => W.add_mem) (fun _ _ => W.smul_mem _)
  have le : span R (Set.range v) ≤ W.comap (extendSL R S M) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_span (Set.mem_range_self i)
  have z' := (show extendSL R S M (s • x) ∈ W from le (hv x))
  rw [LinearMap.map_smulₛₗ] at z'
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hu
  simpa only [← mul_smul, hb, one_smul] using W.smul_mem b z'

lemma FiberRank.rank [Module.Finite R M] [IsReduced R] (h : FiberRank R M n) :
    HasRank R M n := by
  apply HasRank.of_principal_locus
  intro p
  obtain ⟨s, ns, v, hv⟩ := cover h p
  let S := Localization.Away s
  have us : IsUnit (algebraMap R S s) := IsLocalization.Away.algebraMap_isUnit _
  refine ⟨s, ns, HasRank.to_principal_locus s ?_ (isBC_extendSL R S M)⟩
  suffices lin : LinearIndependent S (fun i => extendSL R S M (v i)) by
    simpa using HasRank.of_basis (Basis.mk lin (span_unit hv S us).ge)
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  obtain ⟨d, a, e⟩ := IsLocalization.Away.surj s (w j)
  suffices ha : a * s = 0 by
    have ea := congrArg (algebraMap R S) ha
    rw [map_mul, ← e, map_zero, mul_assoc] at ea
    exact ((us.pow d).mul us).mul_right_cancel (ea.trans (zero_mul _).symm)
  suffices a * s ∈ nilradical R from (mem_nilradical.mp this).eq_zero
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro q hq
  have : q.IsPrime := hq
  by_cases hs : s ∈ q
  · exact q.mul_mem_left _ hs
  apply q.mul_mem_right
  rw [← q.ker_algebraMap_residueField] at hs ⊢
  have hu := isUnit_iff_ne_zero.mpr (show algebraMap R q.ResidueField s ≠ 0 from hs)
  let τ : S →+* q.ResidueField := IsLocalization.Away.lift s hu
  have eτ : τ.comp (algebraMap R S) = _ := IsLocalization.Away.lift_comp ..
  have : RingHomCompTriple _ _ _ := ⟨eτ⟩
  obtain ⟨f, hf⟩ := (isBC_extendSL R S M).exists_liftₛₗ τ (extendSL R q.ResidueField M)
  obtain ⟨b, hb⟩ := HasRank.basis_of_spanning (by simpa using h ⟨q, inferInstance⟩) (span_unit hv _ hu)
  have hz : τ (w j) = 0 := by
    refine Fintype.linearIndependent_iff.mp b.linearIndependent (τ ∘ w) ?_ j
    simpa only [map_sum, LinearMap.map_smulₛₗ, hf, map_zero, hb, Function.comp_apply]
      using congrArg f hw
  rw [RingHom.mem_ker, ← eτ, RingHom.comp_apply, ← e, map_mul, hz, zero_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
