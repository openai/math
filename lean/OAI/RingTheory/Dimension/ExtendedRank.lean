module

public import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Countable
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Module rank in the extended natural numbers

`enatRank R M` records finite ranks exactly and sends all infinite ranks
to `⊤`. We prove rank-nullity, dimension bounds on independent families,
and invariance under localization. The localization formula also yields
countability of torsion-free modules of finite rank over countable domains.
-/

@[expose] public section

open Function Set
open scoped nonZeroDivisors

namespace OAI.RingTheory.Dimension

/-- Extended natural module rank. -/
noncomputable def enatRank (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : ℕ∞ :=
  (Module.rank R M).toENat

section

variable {R M N ι : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable {n : ℕ}

lemma enatRank_def : enatRank R M = (Module.rank R M).toENat := rfl

lemma enatRank_eq_natCast : enatRank R M = n ↔ Module.rank R M = n :=
  Cardinal.toENat_eq_natCast

lemma enatRank_le_natCast : enatRank R M ≤ n ↔ Module.rank R M ≤ n :=
  Cardinal.toENat_le_natCast

lemma natCast_le_enatRank : n ≤ enatRank R M ↔ n ≤ Module.rank R M :=
  Cardinal.natCast_le_toENat

lemma natCast_le_enatRank_iff [Nontrivial R] :
    n ≤ enatRank R M ↔ ∃ v : Fin n → M, LinearIndependent R v :=
  natCast_le_enatRank.trans Module.le_rank_iff

variable (R M) in
lemma enatRank_toNat : (enatRank R M).toNat = Module.finrank R M :=
  Cardinal.toNat_toENat _

lemma LinearIndependent.card_le_enatRank [Nontrivial R] {v : ι → M}
    (hv : LinearIndependent R v) : ENat.card ι ≤ enatRank R M := by
  simpa [enatRank, ENat.card] using Cardinal.toENat.monotone' hv.cardinal_lift_le_rank

lemma LinearIndepOn.encard_le_enatRank [Nontrivial R] {v : ι → M} {s : Set ι}
    (hv : LinearIndepOn R v s) : s.encard ≤ enatRank R M :=
  hv.encard_le_toENat_rank

lemma LinearMap.enatRank_le_of_injective (f : M →ₗ[R] N) (h : Injective f) :
    enatRank R M ≤ enatRank R N := by
  simpa [enatRank] using Cardinal.toENat.monotone' (f.lift_rank_le_of_injective h)

lemma LinearMap.enatRank_le_of_surjective (f : M →ₗ[R] N) (h : Surjective f) :
    enatRank R N ≤ enatRank R M := by
  simpa [enatRank] using Cardinal.toENat.monotone' (f.lift_rank_le_of_surjective h)

lemma LinearEquiv.enatRank_eq (f : M ≃ₗ[R] N) :
    enatRank R M = enatRank R N :=
  le_antisymm (LinearMap.enatRank_le_of_injective f.toLinearMap f.injective)
    (LinearMap.enatRank_le_of_surjective f.toLinearMap f.surjective)

lemma LinearMap.enatRank_range_le (f : M →ₗ[R] N) : enatRank R f.range ≤ enatRank R M := by
  simpa [enatRank] using Cardinal.toENat.monotone' (lift_rank_range_le f)

lemma LinearMap.enatRank_range_of_injective (f : M →ₗ[R] N) (h : Injective f) :
    enatRank R f.range = enatRank R M := by
  simpa [enatRank] using congrArg Cardinal.toENat (lift_rank_range_of_injective f h)

lemma Submodule.enatRank_map_le (s : Submodule R M) (f : M →ₗ[R] N) :
    enatRank R (s.map f) ≤ enatRank R s := by
  simpa [enatRank] using Cardinal.toENat.monotone' (lift_rank_map_le f s)

lemma Submodule.enatRank_le (s : Submodule R M) : enatRank R s ≤ enatRank R M :=
  Cardinal.toENat.monotone' s.rank_le

lemma Submodule.enatRank_mono {s t : Submodule R M} (hst : s ≤ t) :
    enatRank R s ≤ enatRank R t :=
  Cardinal.toENat.monotone' (Submodule.rank_mono hst)

variable (R M) in
@[simp]
lemma enatRank_top : enatRank R (⊤ : Submodule R M) = enatRank R M := by
  rw [enatRank, enatRank, rank_top]

variable (R M) in
@[simp]
lemma enatRank_bot [Nontrivial R] : enatRank R (⊥ : Submodule R M) = 0 := by
  rw [enatRank, rank_bot, map_zero]

section SRC

variable [StrongRankCondition R]

variable (R) in
@[simp]
lemma enatRank_self : enatRank R R = 1 := by
  rw [enatRank, Module.rank_self, map_one]

lemma Module.Basis.card_eq_enatRank (b : Module.Basis ι R M) :
    ENat.card ι = enatRank R M := by
  simpa [enatRank, ENat.card] using congrArg Cardinal.toENat b.mk_eq_rank

variable (R M) in
lemma enatRank_lt_top [Module.Finite R M] : enatRank R M < ⊤ := by
  rw [enatRank, Cardinal.toENat_lt_top]
  exact Module.rank_lt_aleph0 R M

lemma enatRank_lt_top_iff [Module.Free R M] : enatRank R M < ⊤ ↔ Module.Finite R M :=
  Cardinal.toENat_lt_top.trans Module.rank_lt_aleph0_iff

variable (R M) in
lemma finrank_eq_enatRank [Module.Finite R M] : ↑(Module.finrank R M) = enatRank R M := by
  rw [enatRank, ← Module.finrank_eq_rank, map_natCast]

variable (R) in
lemma enatRank_span_le (s : Set M) : enatRank R (Submodule.span R s) ≤ s.encard :=
  Cardinal.toENat.monotone' (rank_span_le s)

variable (R) in
lemma enatRank_span_range_le (v : ι → M) :
    enatRank R (Submodule.span R (range v)) ≤ ENat.card ι :=
  (enatRank_span_le R _).trans (by simpa [Set.encard_univ] using Set.encard_image_le v univ)

lemma enatRank_le_of_span_eq_top {v : ι → M} (h : Submodule.span R (range v) = ⊤) :
    enatRank R M ≤ ENat.card ι := by
  rw [← enatRank_top R M, ← h]
  exact enatRank_span_range_le R v

lemma LinearIndependent.enatRank_span {v : ι → M} (h : LinearIndependent R v) :
    enatRank R (Submodule.span R (range v)) = ENat.card ι :=
  (Module.Basis.card_eq_enatRank (Module.Basis.span h)).symm

lemma LinearIndepOn.enatRank_span {v : ι → M} {s : Set ι} (h : LinearIndepOn R v s) :
    enatRank R (Submodule.span R (v '' s)) = s.encard :=
  toENat_rank_span_set h

variable [Module.Free R M]

variable (R M N) in
lemma enatRank_prod [Module.Free R N] :
    enatRank R (M × N) = enatRank R M + enatRank R N := by
  rw [enatRank, rank_prod, map_add, Cardinal.toENat_lift, Cardinal.toENat_lift]
  rfl

variable (R M) in
lemma enatRank_finsupp (ι : Type*) :
    enatRank R (ι →₀ M) = ENat.card ι * enatRank R M := by
  rw [enatRank, rank_finsupp, map_mul, Cardinal.toENat_lift, Cardinal.toENat_lift]
  rfl

variable (R M) in
lemma enatRank_fun (ι : Type*) [Finite ι] :
    enatRank R (ι → M) = ENat.card ι * enatRank R M := by
  have := Fintype.ofFinite ι
  rw [enatRank, rank_fun_eq_lift_mul, map_mul, map_natCast, Cardinal.toENat_lift,
    ENat.card_eq_coe_fintype_card]
  rfl

end SRC
end Semiring

lemma enatRank_mul_enatRank (R S M : Type*) [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R S] [Module S M] [Module R M] [IsScalarTower R S M]
    [StrongRankCondition R] [StrongRankCondition S] [Module.Free R S] [Module.Free S M] :
    enatRank R S * enatRank S M = enatRank R M := by
  simpa only [enatRank, map_mul, Cardinal.toENat_lift] using
    congrArg Cardinal.toENat (lift_rank_mul_lift_rank R S M)

section TorsionFree

variable [Ring R] [AddCommGroup M] [Module R M] [IsDomain R] [Module.IsTorsionFree R M]

lemma enatRank_zero_iff : enatRank R M = 0 ↔ Subsingleton M :=
  Cardinal.toENat_eq_zero.trans rank_zero_iff

variable (R M) in
lemma enatRank_pos [Nontrivial M] : 0 < enatRank R M :=
  pos_iff_ne_zero.mpr <| enatRank_zero_iff.not.mpr (not_subsingleton _)

lemma Submodule.enatRank_eq_zero {s : Submodule R M} : enatRank R s = 0 ↔ s = ⊥ :=
  Cardinal.toENat_eq_zero.trans Submodule.rank_eq_zero

end TorsionFree

end

section RankNullity

universe u

variable {R N : Type*} {M : Type u}
variable [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [HasRankNullity.{u} R]

lemma Submodule.enatRank_quotient_add_enatRank (s : Submodule R M) :
    enatRank R (M ⧸ s) + enatRank R s = enatRank R M := by
  simpa only [enatRank, map_add] using congrArg Cardinal.toENat s.rank_quotient_add_rank

lemma Submodule.enatRank_sup_add_enatRank_inf_eq (s t : Submodule R M) :
    enatRank R ↥(s ⊔ t) + enatRank R ↥(s ⊓ t) = enatRank R s + enatRank R t := by
  simpa only [enatRank, map_add] using congrArg Cardinal.toENat (s.rank_sup_add_rank_inf_eq t)

lemma Submodule.enatRank_sup_le (s t : Submodule R M) :
    enatRank R ↥(s ⊔ t) ≤ enatRank R s + enatRank R t := by
  rw [← Submodule.enatRank_sup_add_enatRank_inf_eq s]
  exact le_self_add

lemma LinearMap.enatRank_range_add_enatRank_ker (f : M →ₗ[R] N) :
    enatRank R f.range + enatRank R f.ker = enatRank R M := by
  rw [← LinearEquiv.enatRank_eq f.quotKerEquivRange]
  exact Submodule.enatRank_quotient_add_enatRank f.ker

lemma Submodule.enatRank_map_mkQ_add_enatRank
    {s t : Submodule R M} (h : s ≤ t) :
    enatRank R (t.map s.mkQ) + enatRank R s = enatRank R t := by
  have e := LinearMap.enatRank_range_add_enatRank_ker (s.mkQ.domRestrict t)
  rwa [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    LinearEquiv.enatRank_eq (Submodule.comapSubtypeEquivOfLe h)] at e

end RankNullity

section DivisionRing

variable {K M N ι : Type*}
variable [DivisionRing K] [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]

lemma Submodule.eq_top_of_enatRank_le {s : Submodule K M}
    (h : enatRank K M ≤ enatRank K s) (hfin : enatRank K M < ⊤) : s = ⊤ := by
  apply Submodule.Quotient.subsingleton_iff.mp
  apply (enatRank_zero_iff (R := K)).mp
  apply le_antisymm _ zero_le
  rw [← ENat.add_le_add_iff_right (lt_of_le_of_lt (Submodule.enatRank_le s) hfin).ne,
    Submodule.enatRank_quotient_add_enatRank s, zero_add]
  exact h

lemma LinearMap.surjective_of_enatRank_range (f : M →ₗ[K] N)
    (h : enatRank K N ≤ enatRank K f.range) (hfin : enatRank K N < ⊤) :
    Surjective f :=
  LinearMap.range_eq_top.mp (Submodule.eq_top_of_enatRank_le h hfin)

lemma LinearMap.injective_of_enatRank_range (f : M →ₗ[K] N)
    (h : enatRank K M ≤ enatRank K f.range) (hfin : enatRank K M < ⊤) :
    Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.enatRank_eq_zero.mp
  apply le_antisymm _ zero_le
  rw [← ENat.add_le_add_iff_left (lt_of_le_of_lt (LinearMap.enatRank_range_le f) hfin).ne,
    LinearMap.enatRank_range_add_enatRank_ker f, add_zero]
  exact h

lemma LinearMap.surjective_of_injective_of_enatRank_le (f : M →ₗ[K] N)
    (hf : Injective f) (h : enatRank K N ≤ enatRank K M) (hfin : enatRank K N < ⊤) :
    Surjective f :=
  LinearMap.surjective_of_enatRank_range f (by rwa [LinearMap.enatRank_range_of_injective f hf]) hfin

lemma LinearMap.injective_of_surjective_of_enatRank_le (f : M →ₗ[K] N)
    (hf : Surjective f) (h : enatRank K M ≤ enatRank K N) (hfin : enatRank K M < ⊤) :
    Injective f :=
  LinearMap.injective_of_enatRank_range f (by rwa [LinearMap.range_eq_top.mpr hf, enatRank_top]) hfin

lemma Submodule.eq_of_le_of_enatRank_le {s t : Submodule K M}
    (hst : s ≤ t) (h : enatRank K t ≤ enatRank K s) (hfin : enatRank K t < ⊤) : s = t := by
  refine le_antisymm hst fun x hx => ?_
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective_of_enatRank_le (Submodule.inclusion hst)
    (Submodule.inclusion_injective hst) h hfin ⟨x, hx⟩
  have : (y : M) = x := congrArg Subtype.val hy
  exact this ▸ y.property

lemma LinearIndependent.span_eq_top_of_enatRank_le {v : ι → M}
    (hv : LinearIndependent K v) (h : enatRank K M ≤ ENat.card ι) (hfin : enatRank K M < ⊤) :
    Submodule.span K (range v) = ⊤ :=
  Submodule.eq_top_of_enatRank_le ((LinearIndependent.enatRank_span hv).symm ▸ h) hfin

lemma linearIndependent_of_enatRank_span {v : ι → M}
    (h : ENat.card ι ≤ enatRank K (Submodule.span K (range v)))
    (hfin : ENat.card ι < ⊤) : LinearIndependent K v := by
  apply LinearMap.injective_of_enatRank_range (Finsupp.linearCombination K v)
  · rwa [enatRank_finsupp, enatRank_self, mul_one, Finsupp.range_linearCombination]
  · rwa [enatRank_finsupp, enatRank_self, mul_one]

lemma linearIndependent_of_span_eq_top_of_card_le {v : ι → M}
    (hv : Submodule.span K (range v) = ⊤)
    (h : ENat.card ι ≤ enatRank K M)
    (hfin : ENat.card ι < ⊤) : LinearIndependent K v :=
  linearIndependent_of_enatRank_span (by rwa [hv, enatRank_top]) hfin

lemma exists_linearIndependent_mem_of_enatRank_span {s : Set M} {n : ℕ}
    (h : enatRank K (Submodule.span K s) = n) :
    ∃ x : Fin n → M, (∀ i, x i ∈ s) ∧
      LinearIndependent K x ∧
      Submodule.span K (range x) = Submodule.span K s := by
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have ht : ENat.card t = n := by
    rw [← LinearIndependent.enatRank_span hli, Subtype.range_coe, hspan, h]
  have := ENat.card_lt_top.mp (show ENat.card t < ⊤ by simp [ht])
  let := Fintype.ofFinite t
  have : Fintype.card t = n := by
    rw [ENat.card_eq_coe_fintype_card] at ht
    exact_mod_cast ht
  let e := (Fintype.equivFinOfCardEq this).symm
  refine ⟨_, ?_, hli.comp e e.injective, ?_⟩
  · intro i
    exact hts (e i).property
  · rw [e.surjective.range_comp, Subtype.range_coe, hspan]

lemma exists_linearIndependent_of_enatRank_span {v : ι → M} {n : ℕ}
    (h : enatRank K (Submodule.span K (range v)) = n) :
    ∃ f : Fin n → ι, LinearIndependent K (v ∘ f) ∧
      Submodule.span K (range (v ∘ f)) = Submodule.span K (range v) := by
  obtain ⟨x, hx, hli, hs⟩ := exists_linearIndependent_mem_of_enatRank_span h
  choose f hf using hx
  have : v ∘ f = x := funext hf
  exact ⟨f, this.symm ▸ hli, this.symm ▸ hs⟩

end DivisionRing

/-- Finite basis indexed by the rank. -/
noncomputable def finBasisOfENatRankEq (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.Free R M] [StrongRankCondition R]
    {n : ℕ} (h : enatRank R M = n) : Module.Basis (Fin n) R M :=
  have := enatRank_lt_top_iff.mp (show enatRank R M < ⊤ by simp [h])
  Module.finBasisOfFinrankEq R M (by rw [← enatRank_toNat, h, ENat.toNat_natCast])

section Localization

open scoped nonZeroDivisors

variable {R M N ι : Type*}
variable [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable (S : Type*) [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]
variable (p : Submonoid R) [IsLocalization p S]
variable (f : M →ₗ[R] N) [IsLocalizedModule p f]

lemma enatRank_localization_eq (hp : p ≤ R⁰) :
    enatRank S N = enatRank R N :=
  congrArg Cardinal.toENat (IsLocalization.rank_eq S p hp)

include f in
lemma enatRank_localizedModule_eq (hp : p ≤ R⁰) : enatRank S N = enatRank R M := by
  rw [enatRank_localization_eq S p hp]
  simpa [enatRank] using congrArg Cardinal.toENat (IsLocalizedModule.lift_rank_eq p f hp)

lemma enatRank_localizedModule_span (hp : p ≤ R⁰) (s : Set M) :
    enatRank S (Submodule.span S (f '' s)) = enatRank R (Submodule.span R s) := by
  rw [← Submodule.localized'_span S p f]
  exact enatRank_localizedModule_eq S p (Submodule.toLocalized' S p f _) hp

lemma enatRank_localization_span (hp : p ≤ R⁰) (s : Set N) :
    enatRank S (Submodule.span S s) = enatRank R (Submodule.span R s) := by
  have := isLocalizedModule_id p N S
  rw [← enatRank_localizedModule_span S p .id hp s,
    LinearMap.id_coe, Set.image_id]

variable (R) [IsDomain R]

/-- Extract a maximal independent subfamily for modules over a domain. -/
lemma exists_linearIndependent_enatRank_span_range (v : ι → M) :
    ∃ s : Set ι, LinearIndependent R (v ∘ ((↑) : s → ι)) ∧
      ENat.card s = enatRank R (Submodule.span R (range v)) := by
  let l := LocalizedModule.mkLinearMap R⁰ M
  obtain ⟨s, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (FractionRing R) (l ∘ v))
    (empty_subset (univ : Set ι))
  refine ⟨s, .of_comp l (hli.linearIndependent.restrict_scalars' _), ?_⟩
  rw [← enatRank_localizedModule_span (FractionRing R) R⁰ l le_rfl,
    ← range_comp]
  rw [image_univ] at hspan
  rw [← le_antisymm (Submodule.span_mono (image_subset_range _ _))
    (Submodule.span_le.mpr hspan)]
  exact (LinearIndepOn.enatRank_span hli).symm

end Localization

/-- Over a countable domain a torsion-free module of finite rank is countable. -/
lemma countable_of_enatRank_lt_top {R M : Type*} [CommRing R] [IsDomain R]
    [Countable R] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (h : enatRank R M < ⊤) : Countable M := by
  have : Countable (FractionRing R) :=
    (IsLocalization.mk'_surjective R⁰).countable
  have h' : enatRank (FractionRing R) (LocalizedModule R⁰ M) < ⊤ := by
    rwa [enatRank_localizedModule_eq _ _ (LocalizedModule.mkLinearMap _ _) le_rfl]
  have := enatRank_lt_top_iff.mp h'
  have : Countable (LocalizedModule R⁰ M) :=
    Finsupp.Countable.of_moduleFinite (R := FractionRing R)
  apply Injective.countable (f := LocalizedModule.mkLinearMap R⁰ M)
  rw [IsLocalizedModule.injective_iff_isRegular R⁰]
  exact fun s => smul_right_injective M (nonZeroDivisors.ne_zero s.property)

/-- Membership in the rational span is detected by clearing a positive integer denominator. -/
lemma mem_span_rat_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    {s : Set M} {x : M} :
    x ∈ Submodule.span ℚ s ↔ ∃ n : ℕ, 0 < n ∧ n • x ∈ Submodule.span ℤ s := by
  have := isLocalizedModule_id ℤ⁰ M ℚ
  have e := Submodule.localized'_span ℚ ℤ⁰ .id s
  rw [LinearMap.id_coe, image_id] at e
  rw [← e, Submodule.mem_localized']
  simp only [IsLocalizedModule.mk'_eq_iff, LinearMap.id_apply, Submonoid.smul_def]
  constructor
  · rintro ⟨_, hy, z, rfl⟩
    refine ⟨_, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero z.property), ?_⟩
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq z with h|h <;> rw [h] at hy <;> simpa using hy
  · rintro ⟨n, hn, hy⟩
    refine ⟨_, hy, ⟨n, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    simp

end OAI.RingTheory.Dimension
