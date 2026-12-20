module

public import OAI.RingTheory.CommonField.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Principal spans over local subalgebras

For a local coefficient ring, every generating set of a nonzero principal span
contains a generator (`Principal.exists_mem_of_ringSpan`). In particular, a nonzero
product is principal exactly when every factor is principal (`principal_prod_iff`).
-/

@[expose] public section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K} {n : ℕ}

/-! ### Basic operations -/

lemma principal_congr (h : extendSpan A M = extendSpan A N) : Principal A M ↔ Principal A N := by
  rw [Principal, Principal, h]

lemma Principal.extend (h : Principal A M) (hle : A ≤ B) : Principal B M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, extendSpan_eq_principalSpan_of_le hle hx⟩

lemma principal_extendSpan (h : A ≤ B) : Principal B (extendSpan A M) ↔ Principal B M :=
  principal_congr (extendSpan_trans h _)

lemma UnitSpan.principal (h : UnitSpan A M) : Principal A M :=
  ⟨1, h.eq.trans (principalSpan_one A).symm⟩

lemma principal_zero (A : Subalgebra k K) : Principal A 0 :=
  ⟨0, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩

lemma principal_one (A : Subalgebra k K) : Principal A 1 :=
  (unitSpan_one A).principal

lemma principal_span_singleton (A : Subalgebra k K) (x : K) : Principal A (k ∙ x) :=
  ⟨x, rfl⟩

lemma principal_principalSpan (A : Subalgebra k K) (x : K) : Principal A (principalSpan A x) :=
  ⟨x, (stable_principalSpan A x).eq⟩

lemma Principal.mul (h : Principal A M) (h' : Principal A N) : Principal A (M * N) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  exact ⟨x * y, mul_principalSpan hx hy⟩

lemma Principal.pow (h : Principal A M) (n : ℕ) : Principal A (M ^ n) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x ^ n, pow_principalSpan hx n⟩

lemma Principal.prod (h : ∀ i ∈ u, Principal A (F i)) :
    Principal A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (Principal A) (fun _ _ => Principal.mul) (principal_one _) h

lemma Principal.finitelyGenerated (h : Principal A M) : FinitelyGenerated A M := by
  obtain ⟨x, hx⟩ := h
  exact ⟨{x}, Set.finite_singleton x, hx⟩

/-! ### Cancellation and duals -/

lemma principalSpan_mul_inv (A : Subalgebra k K) (hx : x ≠ 0) :
    principalSpan A x * principalSpan A x⁻¹ = A.toSubmodule := by
  rw [← principalSpan_mul, mul_inv_cancel₀ hx, principalSpan_one]

lemma Principal.mul_iff (h : Principal A M) (hne : M ≠ 0) :
    Principal A (M * N) ↔ Principal A N := by
  refine ⟨?_, h.mul⟩
  intro h'
  obtain ⟨x, hx⟩ := h
  have hu : UnitSpan A (M * (k ∙ x⁻¹)) := by
    rw [UnitSpan, extendSpan_mul, hx, extendSpan_span_singleton,
      principalSpan_mul_inv _ (generator_ne_zero hx hne)]
  rw [← principal_congr (hu.extendSpan_mul_cancel_left N), mul_right_comm]
  exact h'.mul (principal_span_singleton _ _)

lemma div_eq_principalSpan (h : extendSpan A M = principalSpan A x) (hx : x ≠ 0) :
    A.toSubmodule / M = principalSpan A x⁻¹ := by
  rw [← (stable_self A).div_extendSpan M, h]
  apply le_antisymm
  · intro y hy
    rw [mem_principalSpan_iff_div_mem (inv_ne_zero hx), div_inv_eq_mul]
    exact Submodule.mem_div_iff_forall_mul_mem.mp hy _ (mem_principalSpan_self _ _)
  · rw [Submodule.le_div_iff_mul_le, mul_comm, principalSpan_mul_inv A hx]

lemma Principal.mul_div (h : Principal A M) (hne : M ≠ 0) :
    M * (A.toSubmodule / M) = A.toSubmodule := by
  rw [← (((stable_self A).div M).mul_right M).eq]
  obtain ⟨x, hx⟩ := h
  have h0 := generator_ne_zero hx hne
  rw [extendSpan_mul_left, hx, div_eq_principalSpan hx h0, principalSpan_mul_inv A h0]

lemma Principal.div (h : Principal A M) (hne : M ≠ 0) :
    Principal A (A.toSubmodule / M) := by
  obtain ⟨x, hx⟩ := h
  rw [div_eq_principalSpan hx (generator_ne_zero hx hne)]
  exact principal_principalSpan _ _

lemma Principal.extendSpan_mul_cancel (h : Principal A M) (hne : M ≠ 0)
    {P : Submodule k K} :
    extendSpan A (M * N) ≤ extendSpan A (M * P) ↔ extendSpan A N ≤ extendSpan A P := by
  obtain ⟨x, hx⟩ := h
  rw [extendSpan_mul_left, extendSpan_mul_left, hx]
  constructor
  · intro h' y hy
    rw [← mul_mem_principalSpan_mul_iff (generator_ne_zero hx hne)] at hy ⊢
    exact h' hy
  · intro h' y hy
    obtain ⟨z, hz, rfl⟩ := mem_principalSpan_mul.mp hy
    exact mem_principalSpan_mul.mpr ⟨z, h' hz, rfl⟩

/-! ### Local case -/

lemma principalSpan_unit_mul (x : K) {r : A} (hr : IsUnit r) :
    principalSpan A ((r : K) * x) = principalSpan A x := by
  obtain ⟨r', hr'⟩ := hr.exists_left_inv
  have e : (r' : K) * r = 1 := congrArg (fun a : A => (a : K)) hr'
  apply le_antisymm
  · exact (stable_principalSpan ..).principalSpan_le.mpr (mem_principalSpan.mpr ⟨_, r.prop, rfl⟩)
  · exact (stable_principalSpan ..).principalSpan_le.mpr
      (mem_principalSpan.mpr ⟨_, r'.prop, by rw [← mul_assoc, e, one_mul]⟩)

section Local

variable [IsLocalRing A]

/-- A nonzero principal span has a generator in any generating set. -/
lemma Principal.exists_mem_of_ringSpan (h : Principal A M)
    (hs : extendSpan A M = ringSpan A s) (hne : M ≠ 0) :
    ∃ y ∈ s, extendSpan A M = principalSpan A y := by
  obtain ⟨x, hx⟩ := h
  let I := IsLocalRing.maximalIdeal A
  by_contra hn
  -- Each proposed generator must lie in the maximal ideal times `x`.
  have hle : ringSpan A s ≤ ofIdeal I * (k ∙ x) := by
    rw [((stable_ofIdeal I).mul_left _).ringSpan_le]
    intro y hy
    have hy' : y ∈ principalSpan A x := by
      rw [← hx, hs]
      exact mem_ringSpan A hy
    obtain ⟨r, hr, rfl⟩ := mem_principalSpan.mp hy'
    have hi : (⟨r, hr⟩ : A) ∈ I := by
      intro hu
      exact hn ⟨_, hy, hx.trans (principalSpan_unit_mul x hu).symm⟩
    exact Submodule.mul_mem_mul (coe_mem_ofIdeal.mpr hi) (Submodule.mem_span_singleton_self _)
  rw [← hs, hx] at hle
  -- Applying this to `x` and cancelling gives a contradiction.
  obtain ⟨r, hr, he⟩ := Submodule.mem_mul_span_singleton.mp (hle (mem_principalSpan_self A x))
  have : r = 1 := mul_right_cancel₀ (generator_ne_zero hx hne) (he.trans (one_mul x).symm)
  rw [this] at hr
  have hi : (1 : A) ∈ I := coe_mem_ofIdeal.mp hr
  exact hi isUnit_one

lemma Principal.exists_mem (h : Principal A M) :
    ∃ x ∈ M, extendSpan A M = principalSpan A x := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact ⟨0, zero_mem _, (extendSpan_zero A).trans (principalSpan_zero A).symm⟩
  · exact h.exists_mem_of_ringSpan (ringSpan_coe A M).symm hne

lemma Principal.exists_mem_ne_zero (h : Principal A M) (hne : M ≠ 0) :
    ∃ x ∈ M, x ≠ 0 ∧ extendSpan A M = principalSpan A x := by
  obtain ⟨x, hx, hx'⟩ := h.exists_mem
  exact ⟨x, hx, generator_ne_zero hx' hne, hx'⟩

/-- Principal product implies principal factors over a local ring. -/
lemma Principal.of_mul_left (h : Principal A (M * N)) (hne : M ≠ 0) :
    Principal A N := by
  rcases eq_or_ne N 0 with rfl | hn
  · exact principal_zero A
  have hs : extendSpan A (M * N) = ringSpan A ((M : Set K) * (N : Set K)) := by
    rw [ringSpan, ← Submodule.mul_def]
  have h0 := mul_ne_zero hne hn
  -- Choose a generator which is itself a product.
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hxy⟩ := h.exists_mem_of_ringSpan hs h0
  have hx0 := left_ne_zero_of_mul (generator_ne_zero hxy h0)
  refine ⟨y, extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan A hy, ?_⟩⟩
  intro z hz
  have hz' := mem_extendSpan A (Submodule.mul_mem_mul (show x ∈ M from hx) hz)
  rw [hxy] at hz'
  obtain ⟨r, hr, he⟩ := mem_principalSpan.mp hz'
  rw [mul_left_comm r x] at he
  exact mem_principalSpan.mpr ⟨r, hr, mul_left_cancel₀ hx0 he⟩

lemma Principal.of_mul_right (h : Principal A (M * N)) (hne : N ≠ 0) :
    Principal A M := by
  rw [mul_comm] at h
  exact h.of_mul_left hne

lemma Principal.of_dvd (h : Principal A M) (hd : N ∣ M) (hne : M ≠ 0) :
    Principal A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.of_mul_right (right_ne_zero_of_mul hne)

lemma principal_mul_iff (h : M ≠ 0) (h' : N ≠ 0) :
    Principal A (M * N) ↔ Principal A M ∧ Principal A N :=
  ⟨fun hp => ⟨hp.of_mul_right h', hp.of_mul_left h⟩, fun hp => hp.1.mul hp.2⟩

lemma principal_prod_iff (h : ∀ i ∈ u, F i ≠ 0) :
    Principal A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, Principal A (F i) :=
  ⟨fun hp _ hi => hp.of_dvd (Finset.dvd_prod_of_mem F hi) (Finset.prod_ne_zero_iff.mpr h),
    Principal.prod⟩

lemma Principal.of_pow (h : Principal A (M ^ n)) (hn : n ≠ 0) :
    Principal A M := by
  rcases eq_or_ne M 0 with rfl | hne
  · exact principal_zero A
  · exact h.of_dvd (dvd_pow_self M hn) (pow_ne_zero n hne)

lemma principal_pow_iff (hn : n ≠ 0) :
    Principal A (M ^ n) ↔ Principal A M :=
  ⟨fun h => h.of_pow hn, fun h => h.pow n⟩

lemma Principal.exists_of_iSup {α : Sort*} {F : α → Submodule k K}
    (h : Principal A (⨆ i, F i)) (hne : (⨆ i, F i) ≠ 0) :
    ∃ i, extendSpan A (⨆ j, F j) = extendSpan A (F i) := by
  have hs : extendSpan A (⨆ i, F i) = ringSpan A (⋃ i, (F i : Set K)) := by
    simp only [extendSpan_iSup, ringSpan_iUnion, ringSpan_coe]
  obtain ⟨x, hx, hx'⟩ := h.exists_mem_of_ringSpan hs hne
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, le_antisymm ?_ (extendSpan_mono A (le_iSup F i))⟩
  rw [hx', (stable_extendSpan ..).principalSpan_le]
  exact mem_extendSpan A hi

end Local

end OAI.RingTheory.CommonField
