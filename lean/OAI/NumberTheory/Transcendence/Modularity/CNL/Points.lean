module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Finite points of a compact Noetherian local algebra

Over a compact DVR of characteristic zero. For torsion-free domains, finite
extension points are Zariski dense. We also provide helpers for the topology
of a finite algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing

section
variable (A : Type*) [CommRing A] [IsNoetherianRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]

lemma finite_module_ch (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [TopologicalSpace M] [IsModuleTopology A M] :
    CompactSpace M ∧ T2Space M := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' A M
  have h := IsModuleTopology.isQuotientMap_of_surjective hf
  have := IsModuleTopology.isTopologicalAddGroup A M
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed, ← h.isClosed_preimage]
  exact ⟨hf.compactSpace h.continuous,
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian f.ker)).isClosed⟩

lemma finite_algebra_topology (B : Type*) [CommRing B] [Algebra A B] [Module.Finite A B] :
    ∃ _ : TopologicalSpace B, IsTopologicalRing B ∧ CompactSpace B ∧ T2Space B :=
  letI := moduleTopology A B
  ⟨_, IsModuleTopology.isTopologicalRing A B, finite_module_ch A B⟩

lemma compact_domain_local [IsDomain A] : IsLocalRing A := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  refine .of_unique_max_ideal ⟨m, hm, ?_⟩
  rintro p (hp : p.IsMaximal)
  obtain ⟨n,hn⟩ := directed_le_of_iInter_subset (K := fun n : ℕ => (↑(p^n) : Set A))
    (Antitone.directed_ge fun _ _ h => Ideal.pow_le_pow_right h) (fun _ => inferInstance)
    m.isOpen_of_isMaximal (by
      rw [← Submodule.coe_iInf, Ideal.iInf_pow_eq_bot_of_isDomain _ hp.ne_top]
      exact bot_le (α := Ideal A))
  exact hp.eq_of_le hm.ne_top (fun x hx => hm.isPrime.mem_of_pow_mem _ (hn (Ideal.pow_mem_pow hx n)))

end

lemma prime_avoiding {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hr : x ∈ nonZeroDivisors R) :
    ∃ p : Ideal R, p.IsPrime ∧ x ∉ p ∧ maximalIdeal R ≤ (p ⊔ Ideal.span {x}).radical := by
  classical
  let I := Ideal.span ({x} : Set R)
  have hI := (Ideal.span_singleton_le_iff_mem _).mpr hx
  let q := Ideal.Quotient.mk I
  have := isLocalRing_quotient (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI)
  have := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  obtain ⟨y,hy,h⟩ := exists_parameters (R ⧸ I) (dim_eq _)
  choose z hz using fun i => (show Surjective q from Ideal.Quotient.mk_surjective) (y i)
  let s := Finset.univ.image z
  have hs : (↑s : Set R) = Set.range z := by simp [s]
  let J := Ideal.span (↑s : Set R)
  have le : J ≤ maximalIdeal R := by
    rw [← maximalIdeal_comap q, Ideal.span_le, hs]
    exact Set.range_subset_iff.mpr fun i => Ideal.mem_comap.mpr (hz i ▸ hy i)
  have le' : maximalIdeal R ≤ (J ⊔ I).radical := by
    have : Ideal.span (Set.range y) ≤ J.map q :=
      Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i =>
        hz i ▸ Ideal.mem_map_of_mem q (Ideal.subset_span (hs ▸ Set.mem_range_self i))
    have hh := Ideal.comap_mono (f := q) (h.trans (Ideal.radical_mono this))
    rwa [maximalIdeal_comap, Ideal.comap_radical,
      Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hh
  obtain ⟨p,hp,hpm⟩ := Ideal.exists_minimalPrimes_le le
  have := hp.1.1
  have hpr := le'.trans (Ideal.radical_mono (sup_le_sup hp.1.2 le_rfl))
  refine ⟨p, inferInstance, fun hpx => ?_, hpr⟩
  rw [sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpx), hp.1.1.radical] at hpr
  have hc : s.card ≤ ndim (R ⧸ I) :=
    Finset.card_image_le.trans (by simp)
  have hd := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans (Nat.cast_le.mpr hc)
  rw [hpm.antisymm hpr, ← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,
    ← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hr hx,
    dim_eq, WithBot.coe_natCast, ENat.WithBot.add_one_le_natCast_iff] at hd
  exact hd.false

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

lemma exists_finite_prime {R : CNL O} [IsDomain R] [Module.IsTorsionFree O R]
    {x : R} (hx : x ≠ 0) :
    ∃ p : Ideal R, p.IsPrime ∧ x ∉ p ∧ Module.Finite O (R ⧸ p) ∧
      Module.IsTorsionFree O (R ⧸ p) := by
  obtain ⟨r,hr⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨p,hp,hn,h⟩ := prime_avoiding
    ((maximalIdeal R).mul_mem_left x (CNL.map_mem (algebraMap O R) hr.not_isUnit))
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hx
      (by simpa using (FaithfulSMul.algebraMap_injective O R).ne hr.ne_zero)))
  let B := R ⧸ p
  have := isLocalRing_quotient hp.ne_top
  refine ⟨p,hp,fun hx => hn (p.mul_mem_right _ hx),?_,
    Module.isTorsionFree_iff_algebraMap_injective.mpr ?_⟩
  · have := isAdicComplete O
    rw [← RingHom.finite_algebraMap]
    apply finite_of_radical (algebraMap O B)
    let q := algebraMap R B
    have surj : Surjective q := Ideal.Quotient.mk_surjective
    have := IsLocalHom.of_surjective q surj
    rw [← Ideal.comap_le_comap_iff_of_surjective q surj,
      maximalIdeal_comap, Ideal.comap_radical]
    refine h.trans (Ideal.radical_mono (sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)))
    · exact fun a ha => Ideal.mem_comap.mpr (by rw [show q a = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Ideal.zero_mem _)
    · apply Ideal.mul_mem_left
      rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ hr.not_isUnit
  · rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hk
    apply hn
    apply Ideal.mul_mem_left
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r ∈ RingHom.ker (algebraMap O B)
    rw [eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hk (RingHom.ker_isPrime _))]
    exact hr.not_isUnit

attribute [local instance] FractionRing.liftAlgebra in
lemma finite_to_dvr [CharZero O] (A : Type) [CommRing A] [IsDomain A] [Algebra O A]
    [Module.Finite O A] [Module.IsTorsionFree O A] :
    ∃ (D : CNL O) (_ : IsDomain D) (f : A →ₐ[O] D), Injective f ∧ IsDiscreteValuationRing D ∧
      Module.Finite O D ∧ Module.IsTorsionFree O D := by
  let B := integralClosure O (FractionRing A)
  have := IsIntegralClosure.finite O (FractionRing O) (FractionRing A) B
  let g := IsScalarTower.toAlgHom O A (FractionRing A)
  let f := g.codRestrict B fun x => (Algebra.IsIntegral.isIntegral (R := O) x).map g
  have hf : Injective f := fun _ _ h => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)
  have hinj : Injective (algebraMap O B) := by
    simp_rw [Injective, ← f.commutes, hf.eq_iff]
    exact FaithfulSMul.algebraMap_injective O A
  have ne : ¬IsField B := (Algebra.IsIntegral.isField_iff_isField hinj).not.mp
    (IsDiscreteValuationRing.not_isField O)
  obtain ⟨_,_,_,_⟩ := finite_algebra_topology O B
  have := compact_domain_local B
  have dvr := ((IsDiscreteValuationRing.TFAE B ne).out 1 3 rfl rfl).mpr inferInstance
  exact ⟨of O B, inferInstanceAs (IsDomain B), f, hf, dvr, inferInstanceAs (Module.Finite O B),
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj⟩

open scoped TensorProduct

lemma AbsDomain.tensor_domain [CharZero O] {R : CNL O} (h : R.AbsDomain)
    (A : Type) [CommRing A] [IsDomain A] [Algebra O A] [Module.Finite O A] [Module.IsTorsionFree O A] :
    IsDomain (A ⊗[O] R) := by
  obtain ⟨D,_,f,hf,_,_,_⟩ := finite_to_dvr (O := O) A
  have := h.base_change D
  have := h.torsionFree
  exact Injective.isDomain (Algebra.TensorProduct.map f (AlgHom.id O R))
    (Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf)

end OAI.NumberTheory.Transcendence.Modularity.CNL
