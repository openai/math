module
public import OAI.NumberTheory.RankCircuits.Place
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Extending embeddings

A little field theory over countable subfields of the complex numbers.
Includes extension of places via embeddings in ℂ and Cp.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le (X:=PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]

/-- Extend a pair of embeddings of a countable ring in algebraically
closed fields of continuum cardinality, by transcendence bases. -/
lemma extend_pair_inj [CommRing K] [Nontrivial K] [Countable K]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL,hM]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable [Field K] [Countable K]

lemma extend_pair (i : K →+* ℂ) (j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {p} (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp _)

instance (p) : Nonempty (ℂ ≃+* Cp p) :=
  (extend_pair_Cp (algebraMap ℚ ℂ) (algebraMap ℚ (Cp p))).nonempty

open Polynomial IntermediateField in
lemma exists_of_fixed (i : K →+* ℂ) {z : ℂ}
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z = z) :
    ∃ x, i x = z := by
  let := i.toAlgebra
  let := i.charZero
  have hz : IsAlgebraic K z := by
    by_contra e
    have e' : Transcendental K (z+1) :=
      fun ha => e (by simpa using ha.sub isAlgebraic_one)
    let : Countable K[X] := mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
    obtain ⟨g,hg⟩ := extend_pair_inj
      (aeval (R:=K) z).toRingHom (aeval (R:=K) (z+1)).toRingHom
      (transcendental_iff_injective.mp e) (transcendental_iff_injective.mp e')
      mk_complex mk_complex
    have hx := h g (fun x => by simpa using! hg (C x))
    simpa [hx] using hg X
  let := adjoin.finiteDimensional hz.isIntegral
  let : Countable K⟮z⟯ := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le mk_le_aleph0 le_rfl))
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    intro u hu
    obtain rfl : z = u := (Set.mem_singleton_iff.mp hu).symm
    obtain ⟨g,hg⟩ := extend_pair K⟮z⟯.val.toRingHom j.toRingHom
    exact (hg _).symm.trans (h g fun x => (hg (algebraMap K _ x)).trans (j.commutes x))
  exact (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))

end OAI.NumberTheory.RankCircuits.EC
