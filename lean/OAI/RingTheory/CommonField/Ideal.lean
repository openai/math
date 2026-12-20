module

public import OAI.RingTheory.CommonField.Operations
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Ideals as subspaces of a field

For a subalgebra `A` of a field extension `K/k`, `ofIdeal` realizes each ideal
of `A` as a `k`-subspace of `K`. If `M ≤ A.toSubmodule`, then
`ofIdeal (ideal A M) = extendSpan A M`. This correspondence transports
generating sets, products and extensions of ideals along subalgebra inclusions.
-/

@[expose] public section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {I J : Ideal A} {n : ℕ}

/-! ### Comparisons -/

lemma Stable.ofIdeal_ideal_eq (h : Stable A M) (hle : M ≤ A.toSubmodule) :
    ofIdeal (ideal A M) = M :=
  (ofIdeal_ideal hle).trans h.eq

lemma ofIdeal_injective : Function.Injective (ofIdeal (A := A)) :=
  Function.LeftInverse.injective ideal_ofIdeal

lemma ofIdeal_inj : ofIdeal I = ofIdeal J ↔ I = J :=
  ofIdeal_injective.eq_iff

lemma ofIdeal_mono (h : I ≤ J) : ofIdeal I ≤ ofIdeal J :=
  Submodule.map_mono h

lemma ofIdeal_le_ofIdeal : ofIdeal I ≤ ofIdeal J ↔ I ≤ J :=
  ⟨fun h _ hx => coe_mem_ofIdeal.mp (h (coe_mem_ofIdeal.mpr hx)), ofIdeal_mono⟩

lemma ideal_mono (A : Subalgebra k K) (h : M ≤ N) : ideal A M ≤ ideal A N :=
  fun _ hx => mem_ideal.mpr (extendSpan_mono A h (mem_ideal.mp hx))

lemma ideal_congr (h : extendSpan A M = extendSpan A N) : ideal A M = ideal A N := by
  ext
  rw [mem_ideal, mem_ideal, h]

lemma ideal_extendSpan (h : A ≤ B) (M : Submodule k K) : ideal B (extendSpan A M) = ideal B M :=
  ideal_congr (extendSpan_trans h _)

lemma ideal_eq_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A M = ideal A N ↔ extendSpan A M = extendSpan A N := by
  rw [← ofIdeal_inj, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_eq (h : M ≤ A.toSubmodule) :
    ideal A M = I ↔ extendSpan A M = ofIdeal I := by
  rw [← ofIdeal_inj, ofIdeal_ideal h]

lemma le_ideal : I ≤ ideal A M ↔ ofIdeal I ≤ extendSpan A M := by
  constructor
  · intro h x hx
    obtain ⟨_, hy, rfl⟩ := mem_ofIdeal.mp hx
    exact mem_ideal.mp (h hy)
  · exact fun h _ hx => mem_ideal.mpr (h (coe_mem_ofIdeal.mpr hx))

lemma ideal_le (h : M ≤ A.toSubmodule) : ideal A M ≤ I ↔ M ≤ ofIdeal I := by
  rw [← ofIdeal_le_ofIdeal, ofIdeal_ideal h, (stable_ofIdeal I).extendSpan_le]

lemma ideal_le_ideal (h : M ≤ A.toSubmodule) :
    ideal A M ≤ ideal A N ↔ extendSpan A M ≤ extendSpan A N := by
  rw [le_ideal, ofIdeal_ideal h]

lemma ofIdeal_bot (A : Subalgebra k K) : ofIdeal (⊥ : Ideal A) = 0 := by
  ext
  simp [mem_ofIdeal, eq_comm]

lemma ofIdeal_eq_zero : ofIdeal I = 0 ↔ I = ⊥ := by
  rw [← ofIdeal_bot A, ofIdeal_inj]

lemma ofIdeal_ne_zero : ofIdeal I ≠ 0 ↔ I ≠ ⊥ := ofIdeal_eq_zero.not

lemma ideal_eq_bot (h : M ≤ A.toSubmodule) : ideal A M = ⊥ ↔ M = 0 := by
  rw [ideal_eq h, ofIdeal_bot, extendSpan_eq_zero]

lemma ideal_ne_bot (h : M ≤ A.toSubmodule) : ideal A M ≠ ⊥ ↔ M ≠ 0 :=
  (ideal_eq_bot h).not

lemma ofIdeal_top (A : Subalgebra k K) : ofIdeal (⊤ : Ideal A) = A.toSubmodule := by
  apply le_antisymm (ofIdeal_le _)
  exact fun x hx => mem_ofIdeal.mpr ⟨⟨x, hx⟩, trivial, rfl⟩

lemma ideal_eq_top (h : M ≤ A.toSubmodule) : ideal A M = ⊤ ↔ UnitSpan A M := by
  rw [ideal_eq h, ofIdeal_top, UnitSpan]

lemma unitSpan_ofIdeal : UnitSpan A (ofIdeal I) ↔ I = ⊤ := by
  rw [← ideal_eq_top (ofIdeal_le I), ideal_ofIdeal]

/-! ### Operations -/

lemma ofIdeal_sup (I J : Ideal A) : ofIdeal (I ⊔ J) = ofIdeal I ⊔ ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_sup, Submodule.map_sup]

lemma ofIdeal_iSup {ι : Sort*} (I : ι → Ideal A) :
    ofIdeal (⨆ i, I i) = ⨆ i, ofIdeal (I i) := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_iSup, Submodule.map_iSup]

lemma ideal_sup (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M ⊔ N) = ideal A M ⊔ ideal A N := by
  rw [ideal_eq (sup_le h h'), extendSpan_sup, ofIdeal_sup, ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_iSup {ι : Sort*} {F : ι → Submodule k K} (h : ∀ i, F i ≤ A.toSubmodule) :
    ideal A (⨆ i, F i) = ⨆ i, ideal A (F i) := by
  rw [ideal_eq (iSup_le h), extendSpan_iSup, ofIdeal_iSup]
  exact iSup_congr fun i => (ofIdeal_ideal (h i)).symm

lemma ofIdeal_mul (I J : Ideal A) : ofIdeal (I * J) = ofIdeal I * ofIdeal J := by
  unfold ofIdeal
  rw [Submodule.restrictScalars_mul, Submodule.map_mul]

lemma ideal_mul (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    ideal A (M * N) = ideal A M * ideal A N := by
  rw [ideal_eq (mul_le_toSubmodule h h'), extendSpan_mul, ofIdeal_mul,
    ofIdeal_ideal h, ofIdeal_ideal h']

lemma ideal_one (A : Subalgebra k K) : ideal A 1 = 1 :=
  ((ideal_eq_top (one_le_toSubmodule A)).mpr (unitSpan_one A)).trans Ideal.one_eq_top.symm

lemma ideal_pow (h : M ≤ A.toSubmodule) (n : ℕ) :
    ideal A (M ^ n) = ideal A M ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ideal_one]
  | succ _ ih => rw [pow_succ, ideal_mul (pow_le_toSubmodule h _) h, ih, pow_succ]

/-- This power formula also holds at exponent zero because the right side
extends the scalar line to the whole coefficient ring. -/
lemma ofIdeal_pow_eq_extendSpan (I : Ideal A) (n : ℕ) :
    ofIdeal (I ^ n) = extendSpan A (ofIdeal I ^ n) := by
  rw [← ideal_ofIdeal I, ← ideal_pow (ofIdeal_le I),
    ofIdeal_ideal (pow_le_toSubmodule (ofIdeal_le I) n), ideal_ofIdeal]

lemma ofIdeal_pow (I : Ideal A) (hn : n ≠ 0) : ofIdeal (I ^ n) = ofIdeal I ^ n := by
  rw [ofIdeal_pow_eq_extendSpan, ((stable_ofIdeal I).pow hn).eq]

lemma Stable.mem_ideal_pow (h : Stable A M) (hle : M ≤ A.toSubmodule)
    (hn : n ≠ 0) {x : A} :
    x ∈ ideal A M ^ n ↔ (x : K) ∈ M ^ n := by
  rw [← ideal_pow hle, mem_ideal, (h.pow hn).eq]

lemma ideal_prod {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}
    (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    ideal A (∏ i ∈ u, F i) = ∏ i ∈ u, ideal A (F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ideal_one]
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ideal_mul h.1 (prod_le_toSubmodule h.2), ih h.2]

/-! ### Generators -/

lemma ofIdeal_span (s : Set A) :
    ofIdeal (Ideal.span s) = ringSpan A ((↑) '' s : Set K) := by
  apply le_antisymm
  · rw [← (stable_ringSpan ..).eq, ← le_ideal, Ideal.span_le]
    exact fun x hx => mem_ideal.mpr (mem_extendSpan _ (mem_ringSpan _ ⟨x, hx, rfl⟩))
  · rw [(stable_ofIdeal _).ringSpan_le]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_ofIdeal.mpr ⟨x, Ideal.subset_span hx, rfl⟩

lemma ofIdeal_span_singleton (x : A) :
    ofIdeal (Ideal.span {x}) = principalSpan A x := by
  rw [ofIdeal_span, Set.image_singleton, principalSpan]

lemma ideal_eq_span_iff (h : M ≤ A.toSubmodule) (s : Set A) :
    ideal A M = Ideal.span s ↔ extendSpan A M = ringSpan A ((↑) '' s : Set K) := by
  rw [ideal_eq h, ofIdeal_span]

lemma ideal_eq_span_singleton_iff (h : M ≤ A.toSubmodule) (x : A) :
    ideal A M = Ideal.span {x} ↔ extendSpan A M = principalSpan A x := by
  rw [ideal_eq h, ofIdeal_span_singleton]

lemma ideal_ringSpan (h : s ⊆ A) :
    ideal A (ringSpan A s) = Ideal.span ((↑) ⁻¹' s) := by
  have le : ringSpan A s ≤ A.toSubmodule := (stable_self A).ringSpan_le.mpr h
  have e : ((↑) '' ((↑) ⁻¹' s : Set A) : Set K) = s := by
    apply Set.Subset.antisymm (Set.image_preimage_subset ..)
    exact fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩
  rw [ideal_eq_span_iff le, e, (stable_ringSpan ..).eq]

lemma ideal_eq_span (h : M ≤ A.toSubmodule) :
    ideal A M = Ideal.span {x : A | (x : K) ∈ M} := by
  change ideal A M = Ideal.span ((↑) ⁻¹' (M : Set K))
  simpa only [ringSpan_coe, ideal_extendSpan le_rfl] using ideal_ringSpan (A := A) (s := M) h

lemma ideal_principalSpan (x : A) : ideal A (principalSpan A x) = Ideal.span {x} := by
  rw [← ofIdeal_span_singleton, ideal_ofIdeal]

lemma ideal_isPrincipal_iff (h : M ≤ A.toSubmodule) :
    (ideal A M).IsPrincipal ↔ Principal A M := by
  rw [Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (ideal_eq_span_singleton_iff h x).mp hx⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ A := extendSpan_le_self.mpr h (extendSpan_eq_principalSpan.mp hx).1
    exact ⟨⟨x, hx'⟩, (ideal_eq_span_singleton_iff h ⟨x, hx'⟩).mpr hx⟩

lemma principal_ofIdeal : Principal A (ofIdeal I) ↔ I.IsPrincipal := by
  rw [← ideal_isPrincipal_iff (ofIdeal_le I), ideal_ofIdeal]

/-! ### Inclusions -/

lemma coe_ofIdeal (I : Ideal A) : (ofIdeal I : Set K) = (↑) '' (I : Set A) :=
  Set.ext fun _ => mem_ofIdeal

lemma ofIdeal_map_eq {R : Type*} [CommRing R] {F : Type*} [FunLike F R B]
    [RingHomClass F R B] (f : F) (I : Ideal R) :
    ofIdeal (I.map f) = ringSpan B ((fun r => (f r : K)) '' (I : Set R)) := by
  rw [← Set.image_image (g := ((↑) : B → K)), ← ofIdeal_span]
  rfl

lemma ofIdeal_map (h : A ≤ B) (I : Ideal A) :
    ofIdeal (I.map (Subalgebra.inclusion h)) = extendSpan B (ofIdeal I) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, coe_ofIdeal]
  rfl

lemma ideal_ofIdeal_of_le (h : A ≤ B) (I : Ideal A) :
    ideal B (ofIdeal I) = I.map (Subalgebra.inclusion h) := by
  rw [← ideal_extendSpan (le_refl B), ← ofIdeal_map h, ideal_ofIdeal]

lemma map_ideal (h : A ≤ B) (hM : M ≤ A.toSubmodule) :
    (ideal A M).map (Subalgebra.inclusion h) = ideal B M := by
  rw [← ideal_ofIdeal_of_le, ofIdeal_ideal hM, ideal_extendSpan h]

end OAI.RingTheory.CommonField
