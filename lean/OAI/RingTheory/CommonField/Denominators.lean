module

public import OAI.RingTheory.CommonField.Span
public import OAI.RingTheory.CommonField.Localization

/-!
# Local criteria for spans in a common field

A finite family in the localized span of a subspace has a common denominator.
For one element, `denominatorIdeal` collects all denominators. This ideal
yields a criterion for membership at each prime and hence for membership in the
original span. We also characterize the localizations at which a span is the
unit ideal, and prove that generators of principal spans descend under domination.
-/

@[expose] public section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {M N : Submodule k K} {x y : K}

lemma Stable.unit_mul_mem_iff (h : Stable R M) (hx : UnitIn R x) :
    x * y ∈ M ↔ y ∈ M :=
  ⟨fun hy ↦ by
    rw [← inv_mul_cancel_left₀ hx.ne_zero y]
    exact h.mul_mem hx.inv_mem hy, h.mul_mem hx.mem⟩

namespace LocalizationOf

lemma mem_extendSpan_iff (h : LocalizationOf A R) :
    x ∈ extendSpan R M ↔ ∃ d ∈ A, UnitIn R d ∧ d * x ∈ extendSpan A M := by
  constructor
  · intro hx
    induction hx using extendSpan_induction with
    | mul x hx y hy =>
      obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator x hx
      exact ⟨d, hd, hu, by rw [← mul_assoc]; exact mul_mem_extendSpan hm hy⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨a, ha, hau, ham⟩ := ih
      obtain ⟨b, hb, hbu, hbm⟩ := jh
      refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
      rw [mul_add, mul_assoc, mul_assoc, mul_left_comm a b]
      exact add_mem ((stable_extendSpan ..).mul_mem hb ham) ((stable_extendSpan ..).mul_mem ha hbm)
  · rintro ⟨d, -, hu, hm⟩
    exact ((stable_extendSpan ..).unit_mul_mem_iff hu).mp (extendSpan_mono₂ h.le le_rfl hm)

/-- Simultaneously clear the denominators of any finite subset of the extended span. -/
lemma exists_common_denominator_extendSpan (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ extendSpan R M) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ extendSpan A M := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, UnitIn.one _, fun _ hx ↦ hx.elim⟩
  | @insert x s _ _ ih =>
    rw [Set.insert_subset_iff] at hm
    obtain ⟨a, ha, hau, ham⟩ := h.mem_extendSpan_iff.mp hm.1
    obtain ⟨b, hb, hbu, hbm⟩ := ih hm.2
    refine ⟨a * b, mul_mem ha hb, hau.mul hbu, ?_⟩
    rintro y (rfl | hy)
    · rw [mul_assoc, mul_left_comm a b]
      exact (stable_extendSpan ..).mul_mem hb ham
    · rw [mul_assoc]
      exact (stable_extendSpan ..).mul_mem ha (hbm y hy)

lemma exists_common_denominator (h : LocalizationOf A R) {s : Set K} (hs : s.Finite)
    (hm : s ⊆ R) :
    ∃ d ∈ A, UnitIn R d ∧ ∀ x ∈ s, d * x ∈ A := by
  simpa only [extendSpan_one, Subalgebra.mem_toSubmodule] using
    h.exists_common_denominator_extendSpan (M := 1) hs (by rw [extendSpan_one]; exact hm)

end LocalizationOf

/-- Denominators taking `x` into the extension of `M`. -/
noncomputable def denominatorIdeal (A : Subalgebra k K) (M : Submodule k K) (x : K) : Ideal A where
  carrier := {d | (d : K) * x ∈ extendSpan A M}
  zero_mem' := by change (0 : K) * x ∈ extendSpan A M; rw [zero_mul]; exact zero_mem _
  add_mem' {d e} hd he := by
    change ((d : K) + e) * x ∈ extendSpan A M
    rw [add_mul]
    exact add_mem hd he
  smul_mem' c d hd := by
    change (c : K) * d * x ∈ extendSpan A M
    rw [mul_assoc]
    exact (stable_extendSpan ..).mul_mem c.prop hd

lemma mem_denominatorIdeal {d : A} :
    d ∈ denominatorIdeal A M x ↔ (d : K) * x ∈ extendSpan A M := Iff.rfl

/-- Membership at a prime is detected by a denominator outside the prime. -/
lemma mem_extendSpan_primeLocalization (p : Ideal A) [p.IsPrime] :
    x ∈ extendSpan (primeLocalization A p) M ↔ ¬ denominatorIdeal A M x ≤ p := by
  rw [(localizationOf_primeLocalization p).mem_extendSpan_iff]
  constructor
  · rintro ⟨d, hd, hu, hm⟩ h
    exact (unitIn_primeLocalization p ⟨d, hd⟩).mp hu (h (mem_denominatorIdeal.mpr hm))
  · intro h
    obtain ⟨d, hd, hdp⟩ := SetLike.not_le_iff_exists.mp h
    exact ⟨d, d.prop, (unitIn_primeLocalization p d).mpr hdp, mem_denominatorIdeal.mp hd⟩

lemma mem_extendSpan_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ extendSpan R M) :
    x ∈ extendSpan A M := by
  have e : denominatorIdeal A M x = ⊤ := by
    by_contra hn
    obtain ⟨p, _, hp⟩ := Ideal.exists_le_maximal _ hn
    exact (mem_extendSpan_primeLocalization p).mp (h _ (localizationOf_primeLocalization p)) hp
  have : (1 : K) * x ∈ extendSpan A M :=
    (mem_denominatorIdeal (d := 1)).mp (by rw [e]; exact trivial)
  rwa [one_mul] at this

lemma extendSpan_le_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M ≤ extendSpan R N) :
    extendSpan A M ≤ extendSpan A N :=
  fun _ hx ↦ mem_extendSpan_of_localizationOf (fun R _ hr ↦ h R hr (extendSpan_mono₂ hr.le le_rfl hx))

lemma extendSpan_eq_of_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → extendSpan R M = extendSpan R N) :
    extendSpan A M = extendSpan A N :=
  le_antisymm (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).le))
    (extendSpan_le_of_localizationOf (fun R _ hr ↦ (h R hr).ge))

lemma mem_of_mem_localizationOf
    (h : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf A R → x ∈ R) :
    x ∈ A := by
  rw [← Subalgebra.mem_toSubmodule, ← extendSpan_one]
  exact mem_extendSpan_of_localizationOf (fun R _ hr ↦ by rw [extendSpan_one]; exact h R hr)

lemma unitSpan_of_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ extendSpan R M) (hu : UnitIn R x) :
    UnitSpan R M := by
  refine unitSpan_iff.mpr ⟨?_, h⟩
  rw [← inv_mul_cancel₀ hu.ne_zero]
  exact (stable_extendSpan ..).mul_mem hu.inv_mem hm

lemma unitSpan_of_mem_unitIn (h : M ≤ R.toSubmodule) (hm : x ∈ M) (hu : UnitIn R x) :
    UnitSpan R M :=
  unitSpan_of_unitIn h (mem_extendSpan R hm) hu

section Local

variable [IsLocalRing R]

lemma UnitSpan.exists_unitIn (h : UnitSpan R M) : ∃ x ∈ M, UnitIn R x := by
  by_contra hn
  have hM : M ≤ ofIdeal (IsLocalRing.maximalIdeal R) := by
    intro x hx
    refine mem_ofIdeal.mpr ⟨⟨x, h.le hx⟩, fun hu ↦ ?_, rfl⟩
    exact hn ⟨x, hx, UnitIn.coe_iff.mpr hu⟩
  have he := (stable_ofIdeal _).extendSpan_le.mpr hM
  have : (1 : R) ∈ IsLocalRing.maximalIdeal R :=
    coe_mem_ofIdeal.mp (he h.one_mem)
  exact this isUnit_one

lemma DominatedBy.of_unitSpan (h : DominatedBy S R) (hle : M ≤ S.toSubmodule) (hu : UnitSpan R M) :
    UnitSpan S M := by
  obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
  exact unitSpan_of_mem_unitIn hle hx (h.reflects_units x (hle hx) hu)

lemma unitSpan_iff_center (h : A ≤ R) (hle : M ≤ A.toSubmodule) :
    UnitSpan R M ↔ ¬ ideal A M ≤ centerPrime h := by
  constructor
  · intro hu hc
    obtain ⟨x, hx, hu⟩ := hu.exists_unitIn
    exact (notMem_centerPrime h ⟨x, hle hx⟩).mpr hu (hc (mem_ideal.mpr (mem_extendSpan A hx)))
  · intro hc
    obtain ⟨x, hx, hu⟩ := SetLike.not_le_iff_exists.mp hc
    exact unitSpan_of_unitIn (fun _ hy ↦ h (hle hy))
      (extendSpan_mono₂ h le_rfl (mem_ideal.mp hx)) ((notMem_centerPrime h x).mp hu)

end Local

lemma unitSpan_primeLocalization_iff (p : Ideal A) [p.IsPrime] (hle : M ≤ A.toSubmodule) :
    UnitSpan (primeLocalization A p) M ↔ ¬ ideal A M ≤ p := by
  rw [unitSpan_iff_center (le_primeLocalization p) hle, centerPrime_primeLocalization]

/-- If `S` dominates `R`, an element of a principal `R`-span that generates
the extended span over `S` already generates over `R`. -/
lemma DominatedBy.generator_descends {g : K} (h : DominatedBy R S) (hp : Principal R M)
    (hg : g ∈ extendSpan R M)
    (he : extendSpan S M = principalSpan S g) (hg0 : g ≠ 0) :
    extendSpan R M = principalSpan R g := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨d, hd, hdg⟩ := mem_principalSpan.mp (hx ▸ hg)
  have hxs : x ∈ principalSpan S g := by
    rw [← he, extendSpan_eq_principalSpan_of_le h.le hx]
    exact mem_principalSpan_self _ _
  obtain ⟨b, hb, hbg⟩ := mem_principalSpan.mp hxs
  have hb' : d * b = 1 := mul_right_cancel₀ hg0 (by rw [mul_assoc, hbg, hdg, one_mul])
  have hdu : UnitIn S d :=
    ⟨h.le hd, by rw [inv_eq_of_mul_eq_one_right hb']; exact hb,
      fun hd0 ↦ zero_ne_one (by rw [← hb', hd0, zero_mul])⟩
  have hbR : b ∈ R :=
    inv_eq_of_mul_eq_one_right hb' ▸ (h.reflects_units d hd hdu).inv_mem
  refine le_antisymm ?_ ((stable_extendSpan ..).principalSpan_le.mpr hg)
  rw [hx, (stable_principalSpan R g).principalSpan_le]
  exact mem_principalSpan.mpr ⟨b, hbR, hbg⟩

end OAI.RingTheory.CommonField
