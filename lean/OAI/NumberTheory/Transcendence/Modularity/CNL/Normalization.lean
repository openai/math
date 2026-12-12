module

import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Dimension and parameters in CNL rings

We use the local form of Noether normalization: a system of parameters on the
closed fiber gives a finite map from formal power series over the base. Over a
DVR or a field, dimension usually shows this is also injective.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

/-! ### Dimension under integral maps

Use incomparability as in `Shared.AffineDimension` for the inequality;
lying over and going up for equality.
-/

section
variable {A B : Type*} [CommRing A] [CommRing B]

lemma comap_strictMono (f : A →+* B) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  intro p q h
  exact Ideal.IsIntegral.under_lt_under (R := A) (I := p.asIdeal) (J := q.asIdeal) h

lemma dim_le_of_integral (f : A →+* B) (hf : f.IsIntegral) :
    ringKrullDim B ≤ ringKrullDim A :=
  Order.krullDim_le_of_strictMono _ (comap_strictMono f hf)

lemma coheight_comap (f : A →+* B) (hf : f.IsIntegral) (p : PrimeSpectrum B) :
    Order.coheight (PrimeSpectrum.comap f p) = Order.coheight p := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  symm
  refine Order.coheight_eq_of_strictMono _ (comap_strictMono f hf) ?_ p
  intro q r h
  obtain ⟨Q, hq, hp, hr⟩ := Ideal.exists_ideal_over_prime_of_isIntegral r.asIdeal q.asIdeal h.le
  have e : PrimeSpectrum.comap f ⟨Q, hp⟩ = r := PrimeSpectrum.ext hr
  exact ⟨_, lt_of_le_of_ne hq fun he ↦ h.ne (he ▸ e), e⟩

lemma dim_eq_of_integral (f : A →+* B) (hf : f.IsIntegral) (hi : Injective f) :
    ringKrullDim B = ringKrullDim A := by
  simp_rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  rw [← (hf.comap_surjective hi).iSup_comp]
  simp [coheight_comap f hf]

variable (A)

/-- Dimension as a natural number; for use with finite-dimensional rings. -/
def ndim : ℕ := (ringKrullDim A).unbotD 0 |>.toNat

lemma dim_eq [FiniteRingKrullDim A] : ringKrullDim A = ndim A := by
  have h0 := ringKrullDim_ne_bot (R := A)
  have ht := ringKrullDim_lt_top (R := A)
  unfold ndim
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp h0
  rw [← hn] at ht ⊢
  change (n : WithBot ℕ∞) = (n.toNat : ℕ∞)
  rw [ENat.natCast_toNat ((WithBot.coe_lt_coe.mp ht).ne)]

variable {A}

lemma injective_of_integral [IsDomain A] [FiniteRingKrullDim A]
    (f : A →+* B) (hf : f.IsIntegral) (hd : ringKrullDim A ≤ ringKrullDim B) :
    Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro a ha
  by_contra hn
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (RingHom.ker f))
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hn)
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have h' := hd.trans (dim_le_of_integral f.kerLift
    (RingHom.IsIntegral.tower_top (Ideal.Quotient.mk _) _ hf))
  have e := (add_le_add_left h' 1).trans h
  rw [dim_eq] at e
  exact (Nat.lt_succ_self _).not_ge (by exact_mod_cast e)

end

/-! ### Finiteness criterion -/

section

variable {R : Type*} [CommRing R]

private lemma smod_map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {I : Ideal R} {x y : M}
    (h : x ≡ y [SMOD (I • ⊤ : Submodule R M)]) (f : M →ₗ[R] N) :
    f x ≡ f y [SMOD (I • ⊤ : Submodule R N)] :=
  (h.map f).mono (by rw [Submodule.map_smul'']; exact smul_mono_right _ le_top)

-- Coordinatewise, cf. Deep.ATower.Finite.
lemma precomplete_pi (I : Ideal R) {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, IsPrecomplete I (M i)] : IsPrecomplete I ((i : ι) → M i) := by
  classical
  let := Fintype.ofFinite ι
  constructor
  intro x hx
  choose y hy using fun i ↦ IsPrecomplete.prec' (I := I) (fun n ↦ x n i) (fun h ↦
    smod_map (hx h) (LinearMap.proj i))
  refine ⟨y, fun n ↦ ?_⟩
  have h := SModEq.sum (s := Finset.univ) fun i _ ↦ smod_map (hy i n) (LinearMap.single _ M i)
  simpa [Finset.univ_sum_single] using h

lemma finite_of_finite_quotient (I : Ideal R) [IsPrecomplete I R]
    (M : Type*) [AddCommGroup M] [Module R M] [IsHausdorff I M]
    (h : Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))) : Module.Finite R M := by
  let J := (I • ⊤ : Submodule R M)
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (M ⧸ J)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property J.mkQ f J.mkQ_surjective
  have := precomplete_pi I (fun _ : Fin n ↦ R)
  exact Module.Finite.of_surjective g
    (surjective_of_mkQ_comp_surjective (I := I) (hg.symm ▸ hf))

end

section
variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]

lemma finite_quotient_of_le_radical {I : Ideal S} (h : maximalIdeal S ≤ I.radical) :
    Finite (S ⧸ I) := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)
  have := finiteQuotient S n
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hn)

variable [IsLocalRing R] [IsPrecomplete (maximalIdeal R) R]

theorem finite_of_radical (f : R →+* S)
    (h : maximalIdeal S ≤ ((maximalIdeal R).map f).radical) :
    f.Finite := by
  let := f.toAlgebra
  have := isAdicComplete S
  have : IsHausdorff (maximalIdeal R) S :=
    IsHausdorff.of_map (show (maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S from
      Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ CNL.map_mem _ hx)
  apply finite_of_finite_quotient (maximalIdeal R) S
  have : Finite (S ⧸ (maximalIdeal R • ⊤ : Submodule R S)) := by
    rw [Ideal.smul_top_eq_map]
    change Finite (S ⧸ (maximalIdeal R).map (algebraMap R S))
    exact finite_quotient_of_le_radical h
  exact Module.Finite.of_finite

end

/-! ### Parameters -/

section

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

variable (A) in
lemma exists_parameters {d : ℕ} (hd : ringKrullDim A = d) :
    ∃ x : Fin d → A, (∀ i, x i ∈ maximalIdeal A) ∧
      maximalIdeal A ≤ (Ideal.span (Set.range x)).radical := by
  obtain ⟨s, hs, he⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal A)
  rw [← maximalIdeal_height_eq_ringKrullDim, ← he] at hd
  have he' : s.card = d := by exact_mod_cast hd
  let e : Fin d ≃ s := (Fintype.equivFinOfCardEq (by simpa)).symm
  refine ⟨fun i ↦ e i, fun i ↦ hs.1.2 (Ideal.subset_span (e i).property), ?_⟩
  change _ ≤ (Ideal.span (Set.range (Subtype.val ∘ e))).radical
  rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_val, Ideal.radical_eq_sInf]
  exact le_sInf fun p hp ↦ hs.2 ⟨hp.2, hp.1⟩ (le_maximalIdeal hp.2.ne_top)

variable [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]

lemma approx_of_dense {s : Set A} (hs : Dense s) (a : A) {I : Ideal A}
    (h : maximalIdeal A ≤ I.radical) :
    ∃ b ∈ s, a - b ∈ I :=
  hs.exists_mem_open (U := (fun b ↦ a - b) ⁻¹' I)
    ((isOpen_iff_finite_quotient.mpr (finite_quotient_of_le_radical h)).preimage
      (continuous_const.sub continuous_id'))
    ⟨a, by simp⟩

lemma dense_parameters {s : Set A} (hs : Dense s) {d : ℕ} (hd : ringKrullDim A = d) :
    ∃ y : Fin d → A, (∀ i, y i ∈ s) ∧ (∀ i, y i ∈ maximalIdeal A) ∧
      maximalIdeal A ≤ (Ideal.span (Set.range y)).radical := by
  obtain ⟨x, hx, h⟩ := exists_parameters A hd
  let I := maximalIdeal A * Ideal.span (Set.range x)
  have hI : maximalIdeal A ≤ I.radical := by
    rw [Ideal.radical_mul]; exact le_inf Ideal.le_radical h
  choose y hy he using fun i ↦ approx_of_dense hs (x i) hI
  refine ⟨y, hy, ?_, h.trans (Ideal.radical_mono ?_)⟩
  · intro i
    rw [← sub_sub_cancel (x i) (y i)]
    exact sub_mem (hx i) (Ideal.mul_le_left (he i))
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
    Submodule.mem_sup.mpr ⟨_, Ideal.subset_span (Set.mem_range_self i), _, he i, by abel⟩)

end

/-! ### Normalization -/

def fiberIdeal (O A : Type*) [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] :
    Ideal A :=
  (maximalIdeal O).map (algebraMap O A)

section

variable (O A : Type*) [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A]
    [IsLocalRing A] [IsLocalHom (algebraMap O A)]

lemma fiberIdeal_le : fiberIdeal O A ≤ maximalIdeal A := map_maximalIdeal_le _

lemma fiberIdeal_ne_top : fiberIdeal O A ≠ ⊤ :=
  ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (fiberIdeal_le O A)

scoped instance : IsLocalRing (A ⧸ fiberIdeal O A) :=
  isLocalRing_quotient (fiberIdeal_ne_top O A)

variable [IsNoetherianRing O] [IsNoetherianRing A] [Algebra.HasGoingDown O A]

lemma dim_add_fiber :
    ringKrullDim A = ringKrullDim O + ringKrullDim (A ⧸ fiberIdeal O A) := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    ← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add, WithBot.coe_eq_coe]
  have : IsLocalRing (A ⧸ (maximalIdeal O).map (algebraMap O A)) :=
    inferInstanceAs (IsLocalRing (A ⧸ fiberIdeal O A))
  exact height_map_eq_add

lemma ndim_add_fiber :
    ndim A = ndim O + ndim (A ⧸ fiberIdeal O A) := by
  have := dim_add_fiber O A
  simp only [dim_eq] at this
  exact_mod_cast this

end

variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

theorem finite_normalization (A : CNL O) {d : ℕ}
    (hd : ringKrullDim (A ⧸ fiberIdeal O A) = d) {s : Set A} (hs : Dense s) :
    ∃ f : MvPowerSeries (Fin d) O →ₐ[O] A, f.toRingHom.Finite ∧ ∀ i, f (X i) ∈ s := by
  let q := Ideal.Quotient.mk (fiberIdeal O A)
  have hs' : Dense (q '' s) := by
    intro y
    obtain ⟨a, rfl⟩ := (show Surjective q from Ideal.Quotient.mk_surjective) y
    exact mem_closure_image (CNL.continuous q).continuousAt (hs a)
  obtain ⟨y, hy, hm, h⟩ := dense_parameters hs' hd
  choose x hx he using hy
  obtain ⟨f, hf, hg⟩ := exists_evalPS (Algebra.ofId O A) x
    (fun i hu ↦ hm i (he i ▸ hu.map q))
  refine ⟨f, ?_, fun i ↦ hg i ▸ hx i⟩
  let I := (maximalIdeal (MvPowerSeries (Fin d) O)).map f.toRingHom
  have := isAdicComplete (MvPowerSeries (Fin d) O)
  apply finite_of_radical
  have hI : fiberIdeal O A ≤ I := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, ← f.commutes]
    exact Ideal.mem_map_of_mem f.toRingHom (CNL.map_mem _ ha)
  have hJ : Ideal.span (Set.range y) ≤ I.map q := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    rw [← he, ← hg]
    exact Ideal.mem_map_of_mem q (Ideal.mem_map_of_mem f.toRingHom (X_mem i))
  have := isLocalHom q
  have ff : (I.map q).comap q = I := by
    rw [Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hI]
  change _ ≤ I.radical
  rw [← maximalIdeal_comap q, ← ff, ← Ideal.comap_radical]
  exact Ideal.comap_mono (h.trans (Ideal.radical_mono hJ))

scoped instance {R σ : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _

variable [IsDomain O]

/-- Power series normalization: in the going-down case dimension gives injectivity.
This includes torsion-free algebras over a complete DVR, or algebras over finite fields. -/
theorem normalization (A : CNL O) [Algebra.HasGoingDown O A] {s : Set A} (hs : Dense s) :
    ∃ (d : ℕ) (f : MvPowerSeries (Fin d) O →ₐ[O] A), ndim A = ndim O + d ∧
      Injective f ∧ f.toRingHom.Finite ∧ ∀ i, f (X i) ∈ s := by
  obtain ⟨f, hf, he⟩ := finite_normalization A (dim_eq _) hs
  refine ⟨_, f, ndim_add_fiber O A, injective_of_integral f.toRingHom hf.to_isIntegral ?_, hf, he⟩
  rw [mvPowerSeries_dim, dim_add_fiber O A, dim_eq (A ⧸ fiberIdeal O A), Nat.card_fin]

end OAI.NumberTheory.Transcendence.Modularity.CNL
