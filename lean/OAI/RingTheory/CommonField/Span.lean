module

public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Spans over subalgebras of a common field

Let `K` be a field extension of `k` and `A` a `k`-subalgebra of `K`. For
a `k`-subspace `M` of `K`, the product `extendSpan A M = A.toSubmodule * M` is
the smallest subspace containing `M` that is closed under multiplication by `A`.
Keeping the scalar field `k` fixed lets us compare such spans for different rings.

* `Stable A M` says `M` is already closed under multiplication by `A`.
* `FinitelyGenerated`, `Principal` and `UnitSpan` describe the span over `A`.
* `ideal` and `ofIdeal` identify the stable subspaces contained in `A` with its ideals.

These constructions require neither a common denominator for `M` nor the
assumption that `K` is the fraction field of `A`.
-/

@[expose] public section
noncomputable section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

section Definitions

variable (A M)

/-- Extension to the coefficient ring `A`. -/
def extendSpan : Submodule k K := A.toSubmodule * M

/-- Already stable under the coefficient ring. -/
def Stable : Prop := extendSpan A M = M

/-- Span (over `A`) of a generating set. -/
def ringSpan (s : Set K) : Submodule k K := extendSpan A (Submodule.span k s)

/-- Span (over `A`) of one generator. -/
def principalSpan (x : K) : Submodule k K := ringSpan A {x}

/-- Extension is finitely generated. -/
def FinitelyGenerated : Prop := ∃ s : Set K, s.Finite ∧ extendSpan A M = ringSpan A s

/-- Extension is principal (including zero). -/
def Principal : Prop := ∃ x : K, extendSpan A M = principalSpan A x

/-- Extension is the unit ideal. -/
def UnitSpan : Prop := extendSpan A M = A.toSubmodule

end Definitions

/-! ### Extension -/

lemma mul_mem_extendSpan (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ extendSpan A M :=
  Submodule.mul_mem_mul (show x ∈ A.toSubmodule from hx) hy

lemma le_extendSpan (A : Subalgebra k K) (M : Submodule k K) : M ≤ extendSpan A M := by
  intro x hx
  simpa only [one_mul] using mul_mem_extendSpan (one_mem A) hx

lemma mem_extendSpan (A : Subalgebra k K) (hx : x ∈ M) : x ∈ extendSpan A M :=
  le_extendSpan A M hx

@[elab_as_elim]
lemma extendSpan_induction (hx : x ∈ extendSpan A M) {p : ∀ x, x ∈ extendSpan A M → Prop}
    (mul : ∀ x (hx : x ∈ A) y (hy : y ∈ M), p (x * y) (mul_mem_extendSpan hx hy))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy)) :
    p x hx :=
  Submodule.mul_induction_on' (C := p) mul add hx

lemma extendSpan_mono₂ (h : A ≤ B) (h' : M ≤ N) : extendSpan A M ≤ extendSpan B N :=
  mul_le_mul' (show A.toSubmodule ≤ B.toSubmodule from h) h'

lemma extendSpan_mono (A : Subalgebra k K) (h : M ≤ N) : extendSpan A M ≤ extendSpan A N :=
  extendSpan_mono₂ le_rfl h

lemma extendSpan_sup_ring (A B : Subalgebra k K) (M : Submodule k K) :
    extendSpan (A ⊔ B) M = extendSpan A (extendSpan B M) := by
  rw [extendSpan, extendSpan, extendSpan, ← mul_assoc, Subalgebra.mul_toSubmodule]

lemma extendSpan_trans (h : A ≤ B) (M : Submodule k K) :
    extendSpan B (extendSpan A M) = extendSpan B M := by
  rw [← extendSpan_sup_ring, sup_eq_left.mpr h]

lemma extendSpan_idem (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A (extendSpan A M) = extendSpan A M :=
  extendSpan_trans le_rfl M

lemma extendSpan_toSubmodule (h : A ≤ B) :
    extendSpan B A.toSubmodule = B.toSubmodule := by
  rw [extendSpan, Subalgebra.mul_toSubmodule, sup_eq_left.mpr h]

lemma extendSpan_le_of_le (h : A ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B M ≤ extendSpan B N := by
  simpa only [extendSpan_trans h] using extendSpan_mono B h'

lemma extendSpan_eq_of_le (h : A ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B M = extendSpan B N := by
  rw [← extendSpan_trans h, h', extendSpan_trans h]

lemma extendSpan_zero (A : Subalgebra k K) : extendSpan A 0 = 0 := mul_zero _

lemma extendSpan_one (A : Subalgebra k K) : extendSpan A 1 = A.toSubmodule := mul_one _

lemma extendSpan_eq_zero : extendSpan A M = 0 ↔ M = 0 :=
  ⟨fun h => (le_extendSpan A M).trans_eq h |>.antisymm bot_le, fun h => h ▸ extendSpan_zero A⟩

lemma extendSpan_ne_zero : extendSpan A M ≠ 0 ↔ M ≠ 0 := extendSpan_eq_zero.not

lemma toSubmodule_ne_zero (A : Subalgebra k K) : A.toSubmodule ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨1, one_mem A, one_ne_zero⟩

/-! ### Stability -/

lemma Stable.eq (h : Stable A M) : extendSpan A M = M := h

lemma Stable.mk (h : ∀ x ∈ A, ∀ y ∈ M, x * y ∈ M) : Stable A M :=
  le_antisymm (Submodule.mul_le.mpr h) (le_extendSpan A M)

lemma Stable.mul_mem (h : Stable A M) (hx : x ∈ A) (hy : y ∈ M) : x * y ∈ M := by
  rw [← h.eq]
  exact mul_mem_extendSpan hx hy

lemma Stable.mul_mem_right (h : Stable A M) (hx : x ∈ M) (hy : y ∈ A) : x * y ∈ M :=
  mul_comm y x ▸ h.mul_mem hy hx

lemma Stable.extendSpan_le (h : Stable A N) : extendSpan A M ≤ N ↔ M ≤ N :=
  ⟨fun e => (le_extendSpan _ _).trans e, fun e => (extendSpan_mono A e).trans_eq h.eq⟩

lemma Stable.of_le (h : Stable B M) (hAB : A ≤ B) : Stable A M :=
  .mk fun _ hx _ hy => h.mul_mem (hAB hx) hy

lemma stable_extendSpan (A : Subalgebra k K) (M : Submodule k K) : Stable A (extendSpan A M) :=
  extendSpan_idem A M

lemma stable_self (A : Subalgebra k K) : Stable A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma extendSpan_le_self : extendSpan A M ≤ A.toSubmodule ↔ M ≤ A.toSubmodule :=
  (stable_self A).extendSpan_le

lemma extendSpan_le_extendSpan : extendSpan A M ≤ extendSpan A N ↔ M ≤ extendSpan A N :=
  (stable_extendSpan A N).extendSpan_le

/-! ### Generators -/

lemma stable_ringSpan (A : Subalgebra k K) (s : Set K) : Stable A (ringSpan A s) :=
  stable_extendSpan _ _

lemma mem_ringSpan (A : Subalgebra k K) (hx : x ∈ s) : x ∈ ringSpan A s :=
  mem_extendSpan A (Submodule.subset_span hx)

lemma Stable.ringSpan_le (h : Stable A M) : ringSpan A s ≤ M ↔ s ⊆ M := by
  rw [ringSpan, h.extendSpan_le, Submodule.span_le]

lemma ringSpan_mono (A : Subalgebra k K) (h : s ⊆ t) : ringSpan A s ≤ ringSpan A t :=
  extendSpan_mono A (Submodule.span_mono h)

lemma extendSpan_ringSpan (h : A ≤ B) (s : Set K) : extendSpan B (ringSpan A s) = ringSpan B s :=
  extendSpan_trans h _

lemma ringSpan_coe (A : Subalgebra k K) (M : Submodule k K) :
    ringSpan A (M : Set K) = extendSpan A M := by
  rw [ringSpan, Submodule.span_eq]

lemma stable_principalSpan (A : Subalgebra k K) (x : K) : Stable A (principalSpan A x) :=
  stable_ringSpan _ _

lemma extendSpan_principalSpan (h : A ≤ B) (x : K) :
    extendSpan B (principalSpan A x) = principalSpan B x :=
  extendSpan_ringSpan h _

lemma Stable.principalSpan_le (h : Stable A M) : principalSpan A x ≤ M ↔ x ∈ M := by
  rw [principalSpan, h.ringSpan_le, Set.singleton_subset_iff, SetLike.mem_coe]

lemma mem_principalSpan : y ∈ principalSpan A x ↔ ∃ r ∈ A, r * x = y :=
  Submodule.mem_mul_span_singleton

lemma mem_principalSpan_self (A : Subalgebra k K) (x : K) : x ∈ principalSpan A x :=
  mem_principalSpan.mpr ⟨1, one_mem A, one_mul x⟩

lemma mem_principalSpan_iff_div_mem (hx : x ≠ 0) : y ∈ principalSpan A x ↔ y / x ∈ A := by
  simp [mem_principalSpan, ← eq_div_iff hx]

lemma extendSpan_eq_principalSpan_of_le (h : A ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B M = principalSpan B x := by
  rw [← extendSpan_trans h, h', extendSpan_principalSpan h]

lemma extendSpan_eq_principalSpan :
    extendSpan A M = principalSpan A x ↔ x ∈ extendSpan A M ∧ M ≤ principalSpan A x := by
  rw [← (stable_principalSpan _ _).extendSpan_le, ← (stable_extendSpan _ _).principalSpan_le,
    and_comm, le_antisymm_iff]

lemma principalSpan_one (A : Subalgebra k K) : principalSpan A 1 = A.toSubmodule := by
  rw [principalSpan, ringSpan, ← Submodule.one_eq_span, extendSpan_one]

lemma principalSpan_zero (A : Subalgebra k K) : principalSpan A 0 = 0 := by
  rw [principalSpan, ringSpan, extendSpan_eq_zero]
  simp

lemma principalSpan_eq_zero : principalSpan A x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, principalSpan_zero]⟩
  have := mem_principalSpan_self A x
  rw [h] at this
  exact this

lemma generator_ne_zero (h : extendSpan A M = principalSpan A x) (hne : M ≠ 0) : x ≠ 0 := by
  rwa [Ne, ← principalSpan_eq_zero (A := A), ← h, extendSpan_eq_zero]

lemma unitSpan_iff : UnitSpan A M ↔ 1 ∈ extendSpan A M ∧ M ≤ A.toSubmodule := by
  rw [UnitSpan, ← principalSpan_one, extendSpan_eq_principalSpan]

lemma UnitSpan.eq (h : UnitSpan A M) : extendSpan A M = A.toSubmodule := h

lemma UnitSpan.one_mem (h : UnitSpan A M) : 1 ∈ extendSpan A M := (unitSpan_iff.mp h).1

lemma UnitSpan.le (h : UnitSpan A M) : M ≤ A.toSubmodule := (unitSpan_iff.mp h).2

/-! ### Genuine ideals -/

/-- Ideal given by intersecting the extension with `A`. See `ofIdeal_ideal` for
the common case `M ≤ A.toSubmodule`. -/
def ideal (A : Subalgebra k K) (M : Submodule k K) : Ideal A where
  carrier := {x | (x : K) ∈ extendSpan A M}
  zero_mem' := (extendSpan A M).zero_mem
  add_mem' h h' := (extendSpan A M).add_mem h h'
  smul_mem' a _ h := (stable_extendSpan A M).mul_mem a.prop h

/-- View an ideal in the overfield. -/
def ofIdeal (I : Ideal A) : Submodule k K :=
  (I.restrictScalars k).map A.val.toLinearMap

lemma mem_ideal {x : A} : x ∈ ideal A M ↔ (x : K) ∈ extendSpan A M := Iff.rfl

lemma mem_ofIdeal {I : Ideal A} : x ∈ ofIdeal I ↔ ∃ y ∈ I, (y : K) = x :=
  Submodule.mem_map

lemma coe_mem_ofIdeal {I : Ideal A} {x : A} : (x : K) ∈ ofIdeal I ↔ x ∈ I := by
  simp [mem_ofIdeal]

lemma ofIdeal_le (I : Ideal A) : ofIdeal I ≤ A.toSubmodule := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_ofIdeal.mp hx
  exact y.prop

lemma stable_ofIdeal (I : Ideal A) : Stable A (ofIdeal I) := by
  apply Stable.mk
  intro x hx y hy
  obtain ⟨y, hy', rfl⟩ := mem_ofIdeal.mp hy
  exact mem_ofIdeal.mpr ⟨_, I.mul_mem_left ⟨x, hx⟩ hy', rfl⟩

lemma ideal_ofIdeal (I : Ideal A) : ideal A (ofIdeal I) = I := by
  ext
  rw [mem_ideal, (stable_ofIdeal I).eq, coe_mem_ofIdeal]

lemma ofIdeal_ideal (h : M ≤ A.toSubmodule) : ofIdeal (ideal A M) = extendSpan A M := by
  ext x
  rw [mem_ofIdeal]
  constructor
  · rintro ⟨_, h', rfl⟩
    exact h'
  · exact fun hx => ⟨⟨x, extendSpan_le_self.mpr h hx⟩, hx, rfl⟩

end OAI.RingTheory.CommonField
