module

public import OAI.RingTheory.CommonField.Span

/-!
# Products and sums of spans

Extension to a subalgebra preserves binary products and arbitrary sums. The
multiplicative identity in `Submodule k K` is the image of `k`, which extends to
the whole coefficient ring. The congruences `extendSpan_pow_congr` and
`extendSpan_prod_congr` account for this also at exponent zero and for empty products.
-/

@[expose] public section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F G : ι → Submodule k K} {n : ℕ}

/-! ### Multiplication -/

lemma extendSpan_mul_left (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * N :=
  (mul_assoc _ _ _).symm

lemma extendSpan_mul_right (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = M * extendSpan A N :=
  mul_left_comm _ _ _

lemma extendSpan_mul (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A M * extendSpan A N := by
  rw [← extendSpan_mul_left, ← extendSpan_mul_right, extendSpan_idem]

lemma extendSpan_pow (A : Subalgebra k K) (M : Submodule k K) (hn : n ≠ 0) :
    extendSpan A (M ^ n) = (extendSpan A M) ^ n := by
  rw [extendSpan, extendSpan, mul_pow, A.isIdempotentElem_toSubmodule.pow_eq hn]

lemma extendSpan_pow_extendSpan (A : Subalgebra k K) (M : Submodule k K) (n : ℕ) :
    extendSpan A ((extendSpan A M) ^ n) = extendSpan A (M ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← extendSpan_pow A M hn, extendSpan_idem]

lemma extendSpan_pow_mono (h : extendSpan A M ≤ extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) ≤ extendSpan A (N ^ n) := by
  simpa only [extendSpan_pow_extendSpan] using extendSpan_mono A (pow_le_pow_left' h n)

lemma extendSpan_pow_congr (h : extendSpan A M = extendSpan A N) (n : ℕ) :
    extendSpan A (M ^ n) = extendSpan A (N ^ n) := by
  rw [← extendSpan_pow_extendSpan, h, extendSpan_pow_extendSpan]

lemma extendSpan_prod (A : Subalgebra k K) (F : ι → Submodule k K) (hu : u.Nonempty) :
    extendSpan A (∏ i ∈ u, F i) = ∏ i ∈ u, extendSpan A (F i) := by
  simp only [extendSpan, Finset.prod_mul_distrib, Finset.prod_const,
    A.isIdempotentElem_toSubmodule.pow_eq hu.card_pos.ne']

lemma extendSpan_prod_extendSpan (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∏ i ∈ u, extendSpan A (F i)) = extendSpan A (∏ i ∈ u, F i) := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp
  · rw [← extendSpan_prod A F hu, extendSpan_idem]

lemma extendSpan_prod_mono (h : ∀ i ∈ u, extendSpan A (F i) ≤ extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) ≤ extendSpan A (∏ i ∈ u, G i) := by
  simpa only [extendSpan_prod_extendSpan] using extendSpan_mono A (Finset.prod_le_prod h)

lemma extendSpan_prod_congr (h : ∀ i ∈ u, extendSpan A (F i) = extendSpan A (G i)) :
    extendSpan A (∏ i ∈ u, F i) = extendSpan A (∏ i ∈ u, G i) := by
  rw [← extendSpan_prod_extendSpan, Finset.prod_congr rfl h, extendSpan_prod_extendSpan]

lemma prod_mem_prodSubmodule {z : ι → K} (h : ∀ i ∈ u, z i ∈ F i) :
    (∏ i ∈ u, z i) ∈ ∏ i ∈ u, F i := by
  rw [← Submodule.span_singleton_le_iff_mem, ← Submodule.prod_span_singleton]
  exact Finset.prod_le_prod fun i hi => (Submodule.span_singleton_le_iff_mem _ _).mpr (h i hi)

lemma prod_mem_extendSpan {z : ι → K} (h : ∀ i ∈ u, z i ∈ extendSpan A (F i)) :
    (∏ i ∈ u, z i) ∈ extendSpan A (∏ i ∈ u, F i) := by
  rw [← extendSpan_prod_extendSpan]
  exact mem_extendSpan _ (prod_mem_prodSubmodule h)

lemma pow_mem_extendSpan (h : x ∈ extendSpan A M) (n : ℕ) : x ^ n ∈ extendSpan A (M ^ n) := by
  rw [← extendSpan_pow_extendSpan]
  exact mem_extendSpan _ (Submodule.pow_mem_pow _ h n)

lemma Stable.mul_left (h : Stable A M) (N : Submodule k K) : Stable A (M * N) := by
  rw [Stable, extendSpan_mul_left, h.eq]

lemma Stable.mul_right (h : Stable A M) (N : Submodule k K) : Stable A (N * M) := by
  rw [Stable, extendSpan_mul_right, h.eq]

lemma Stable.of_factor (h : Stable A M) (hd : M ∣ N) : Stable A N := by
  obtain ⟨_, rfl⟩ := hd
  exact h.mul_left _

lemma Stable.pow (h : Stable A M) (hn : n ≠ 0) : Stable A (M ^ n) := by
  rw [Stable, extendSpan_pow _ _ hn, h.eq]

lemma Stable.prod (hu : u.Nonempty) (h : ∀ i ∈ u, Stable A (F i)) :
    Stable A (∏ i ∈ u, F i) := by
  rw [Stable, extendSpan_prod _ _ hu]
  exact Finset.prod_congr rfl h

lemma Stable.mul_le (h : Stable A M) (hle : N ≤ A.toSubmodule) : M * N ≤ M :=
  Submodule.mul_le.mpr fun _ hx _ hy => h.mul_mem_right hx (hle hy)

lemma mul_le_toSubmodule (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    M * N ≤ A.toSubmodule :=
  (mul_le_mul' h le_rfl).trans ((stable_self _).mul_le h')

lemma one_le_toSubmodule (A : Subalgebra k K) : 1 ≤ A.toSubmodule :=
  Submodule.one_le.mpr (one_mem A)

lemma pow_le_toSubmodule (h : M ≤ A.toSubmodule) (n : ℕ) : M ^ n ≤ A.toSubmodule := by
  induction n with
  | zero => rw [pow_zero]; exact one_le_toSubmodule _
  | succ _ ih => rw [pow_succ]; exact mul_le_toSubmodule ih h

lemma prod_le_toSubmodule (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    (∏ i ∈ u, F i) ≤ A.toSubmodule :=
  Finset.prod_induction F (· ≤ A.toSubmodule) (fun _ _ => mul_le_toSubmodule) (one_le_toSubmodule A) h

lemma pow_le_extendSpan (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ extendSpan A M := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact mul_le_mul' (pow_le_toSubmodule h a) le_rfl

lemma Stable.pow_le (h : Stable A M) (hle : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    M ^ n ≤ M :=
  (pow_le_extendSpan hle hn).trans_eq h.eq

/-! ### Sums -/

lemma extendSpan_sup (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M ⊔ N) = extendSpan A M ⊔ extendSpan A N :=
  Submodule.mul_sup _ _ _

lemma extendSpan_add (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M + N) = extendSpan A M + extendSpan A N :=
  mul_add _ _ _

lemma extendSpan_iSup {α : Sort*} (A : Subalgebra k K) (F : α → Submodule k K) :
    extendSpan A (⨆ i, F i) = ⨆ i, extendSpan A (F i) :=
  Submodule.mul_iSup _ _

lemma extendSpan_sum (A : Subalgebra k K) (u : Finset ι) (F : ι → Submodule k K) :
    extendSpan A (∑ i ∈ u, F i) = ∑ i ∈ u, extendSpan A (F i) :=
  Finset.mul_sum _ _ _

lemma stable_zero (A : Subalgebra k K) : Stable A 0 := extendSpan_zero A

lemma Stable.sup (h : Stable A M) (h' : Stable A N) : Stable A (M ⊔ N) := by
  rw [Stable, extendSpan_sup, h.eq, h'.eq]

lemma Stable.add (h : Stable A M) (h' : Stable A N) : Stable A (M + N) := h.sup h'

lemma Stable.iSup {α : Sort*} {F : α → Submodule k K} (h : ∀ i, Stable A (F i)) :
    Stable A (⨆ i, F i) := by
  rw [Stable, extendSpan_iSup]
  exact iSup_congr h

lemma Stable.sum (h : ∀ i ∈ u, Stable A (F i)) : Stable A (∑ i ∈ u, F i) := by
  rw [Stable, extendSpan_sum]
  exact Finset.sum_congr rfl h

/-! ### Quotients -/

lemma Stable.div (h : Stable A M) (N : Submodule k K) : Stable A (M / N) := by
  apply Stable.mk
  simp only [Submodule.mem_div_iff_forall_mul_mem]
  intro r hr x hx y hy
  rw [mul_assoc]
  exact h.mul_mem hr (hx _ hy)

lemma Stable.div_extendSpan (h : Stable A M) (N : Submodule k K) : M / extendSpan A N = M / N := by
  apply eq_of_forall_le_iff
  intro P
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul_right, h.extendSpan_le,
    Submodule.le_div_iff_mul_le]

lemma extendSpan_div_le (A : Subalgebra k K) (M N : Submodule k K) :
    extendSpan A (M / N) ≤ extendSpan A M / extendSpan A N := by
  rw [Submodule.le_div_iff_mul_le, ← extendSpan_mul]
  exact extendSpan_mono A (Submodule.le_div_iff_mul_le.mp le_rfl)

/-! ### Generators -/

lemma ringSpan_empty (A : Subalgebra k K) : ringSpan A ∅ = 0 := by
  rw [ringSpan, Submodule.span_empty]
  exact extendSpan_zero A

lemma ringSpan_union (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s ∪ t) = ringSpan A s ⊔ ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, Submodule.span_union, extendSpan_sup]

lemma ringSpan_iUnion {α : Sort*} (A : Subalgebra k K) (s : α → Set K) :
    ringSpan A (⋃ i, s i) = ⨆ i, ringSpan A (s i) := by
  unfold ringSpan
  rw [Submodule.span_iUnion, extendSpan_iSup]

lemma ringSpan_mul (A : Subalgebra k K) (s t : Set K) :
    ringSpan A (s * t) = ringSpan A s * ringSpan A t := by
  rw [ringSpan, ringSpan, ringSpan, ← Submodule.span_mul_span, extendSpan_mul]

lemma principalSpan_mul (A : Subalgebra k K) (x y : K) :
    principalSpan A (x * y) = principalSpan A x * principalSpan A y := by
  rw [principalSpan, principalSpan, principalSpan, ← ringSpan_mul, Set.singleton_mul_singleton]

lemma extendSpan_span_singleton (A : Subalgebra k K) (x : K) :
    extendSpan A (k ∙ x) = principalSpan A x := rfl

lemma mul_principalSpan (h : extendSpan A M = principalSpan A x)
    (h' : extendSpan A N = principalSpan A y) :
    extendSpan A (M * N) = principalSpan A (x * y) := by
  rw [extendSpan_mul, h, h', principalSpan_mul]

lemma prod_principalSpan {z : ι → K} (h : ∀ i ∈ u, extendSpan A (F i) = principalSpan A (z i)) :
    extendSpan A (∏ i ∈ u, F i) = principalSpan A (∏ i ∈ u, z i) := by
  rw [← extendSpan_span_singleton, ← Submodule.prod_span_singleton]
  exact extendSpan_prod_congr h

lemma pow_principalSpan (h : extendSpan A M = principalSpan A x) (n : ℕ) :
    extendSpan A (M ^ n) = principalSpan A (x ^ n) := by
  rw [← extendSpan_span_singleton, ← Set.singleton_pow, ← Submodule.span_pow]
  exact extendSpan_pow_congr h n

lemma mem_principalSpan_mul : y ∈ principalSpan A x * M ↔ ∃ z ∈ extendSpan A M, x * z = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_left, extendSpan_mul_right,
    Submodule.mem_span_singleton_mul]

lemma mem_mul_principalSpan : y ∈ M * principalSpan A x ↔ ∃ z ∈ extendSpan A M, z * x = y := by
  rw [← extendSpan_span_singleton, ← extendSpan_mul_right, extendSpan_mul_left,
    Submodule.mem_mul_span_singleton]

lemma mul_mem_principalSpan_mul_iff (hx : x ≠ 0) :
    x * y ∈ principalSpan A x * M ↔ y ∈ extendSpan A M := by
  simp [mem_principalSpan_mul, hx]

lemma ringSpan_eq (A : Subalgebra k K) (s : Set K) :
    ringSpan A s = (Submodule.span A s).restrictScalars k := by
  let N : Submodule A K :=
    { (ringSpan A s).toAddSubmonoid with
      smul_mem' := fun r _ h => (stable_ringSpan A s).mul_mem r.prop h }
  apply le_antisymm
  · have h : Stable A ((Submodule.span A s).restrictScalars k) :=
      .mk fun r hr _ hx => (Submodule.span A s).smul_mem ⟨r, hr⟩ hx
    exact h.ringSpan_le.mpr fun _ hx => Submodule.subset_span hx
  · have h : Submodule.span A s ≤ N :=
      Submodule.span_le.mpr fun _ hx => mem_ringSpan A hx
    exact fun _ hx => h hx

lemma mem_ringSpan_iff : x ∈ ringSpan A s ↔ x ∈ Submodule.span A s := by
  rw [ringSpan_eq]
  rfl

lemma extendSpan_eq (A : Subalgebra k K) (M : Submodule k K) :
    extendSpan A M = (Submodule.span A (M : Set K)).restrictScalars k := by
  rw [← ringSpan_eq, ringSpan_coe]

@[elab_as_elim]
lemma ringSpan_induction (hx : x ∈ ringSpan A s) {p : ∀ x, x ∈ ringSpan A s → Prop}
    (mem : ∀ x (hx : x ∈ s), p x (mem_ringSpan A hx))
    (zero : p 0 (zero_mem _))
    (add : ∀ x hx y hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (mul : ∀ x (hx : x ∈ A) y hy, p y hy → p (x * y) ((stable_ringSpan A s).mul_mem hx hy)) :
    p x hx :=
  Submodule.span_induction (p := fun x h => p x (mem_ringSpan_iff.mpr h)) mem zero
    (fun _ _ _ _ => add _ _ _ _) (fun a _ _ => mul _ a.prop _ _) (mem_ringSpan_iff.mp hx)

/-! ### Unit extensions -/

lemma unitSpan_one (A : Subalgebra k K) : UnitSpan A 1 :=
  extendSpan_one A

lemma unitSpan_self (A : Subalgebra k K) : UnitSpan A A.toSubmodule :=
  extendSpan_toSubmodule le_rfl

lemma unitSpan_extendSpan (h : A ≤ B) : UnitSpan B (extendSpan A M) ↔ UnitSpan B M := by
  rw [UnitSpan, UnitSpan, extendSpan_trans h]

lemma UnitSpan.ne_zero (h : UnitSpan A M) : M ≠ 0 := by
  rw [← extendSpan_ne_zero (A := A), h.eq]
  exact toSubmodule_ne_zero _

lemma UnitSpan.extend (h : UnitSpan A M) (hle : A ≤ B) : UnitSpan B M := by
  rw [UnitSpan, ← extendSpan_trans hle, h.eq, extendSpan_toSubmodule hle]

lemma UnitSpan.mono (h : UnitSpan A M) (hm : M ≤ N) (hn : N ≤ A.toSubmodule) : UnitSpan A N :=
  unitSpan_iff.mpr ⟨extendSpan_mono A hm h.one_mem, hn⟩

lemma UnitSpan.extendSpan_mul_cancel_left (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (M * N) = extendSpan A N := by
  rw [extendSpan_mul_left, h.eq]
  rfl

lemma UnitSpan.extendSpan_mul_cancel_right (h : UnitSpan A M) (N : Submodule k K) :
    extendSpan A (N * M) = extendSpan A N := by
  rw [mul_comm, h.extendSpan_mul_cancel_left]

lemma UnitSpan.mul (h : UnitSpan A M) (h' : UnitSpan A N) : UnitSpan A (M * N) := by
  rw [UnitSpan, h.extendSpan_mul_cancel_left, h'.eq]

lemma UnitSpan.pow (h : UnitSpan A M) (n : ℕ) : UnitSpan A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact unitSpan_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma UnitSpan.prod (h : ∀ i ∈ u, UnitSpan A (F i)) : UnitSpan A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (UnitSpan A) (fun _ _ => UnitSpan.mul) (unitSpan_one _) h

lemma unitSpan_pow_iff (h : M ≤ A.toSubmodule) (hn : n ≠ 0) :
    UnitSpan A (M ^ n) ↔ UnitSpan A M := by
  refine ⟨fun H => (unitSpan_extendSpan le_rfl).mp ?_, fun H => H.pow n⟩
  exact H.mono (pow_le_extendSpan h hn) (extendSpan_le_self.mpr h)

lemma unitSpan_mul_iff (h : M ≤ A.toSubmodule) (h' : N ≤ A.toSubmodule) :
    UnitSpan A (M * N) ↔ UnitSpan A M ∧ UnitSpan A N := by
  constructor
  · intro H
    have h₁ : M * N ≤ extendSpan A M := by
      rw [mul_comm]
      exact mul_le_mul' h' le_rfl
    have h₂ : M * N ≤ extendSpan A N := mul_le_mul' h le_rfl
    exact ⟨(unitSpan_extendSpan le_rfl).mp (H.mono h₁ (extendSpan_le_self.mpr h)),
      (unitSpan_extendSpan le_rfl).mp (H.mono h₂ (extendSpan_le_self.mpr h'))⟩
  · exact fun H => H.1.mul H.2

lemma unitSpan_prod_iff (h : ∀ i ∈ u, F i ≤ A.toSubmodule) :
    UnitSpan A (∏ i ∈ u, F i) ↔ ∀ i ∈ u, UnitSpan A (F i) := by
  classical
  refine ⟨?_, UnitSpan.prod⟩
  intro H i hi
  rw [← Finset.mul_prod_erase u F hi] at H
  have h' : ∏ j ∈ u.erase i, F j ≤ A.toSubmodule :=
    prod_le_toSubmodule fun j hj => h j (Finset.mem_of_mem_erase hj)
  exact ((unitSpan_mul_iff (h i hi) h').mp H).1

end OAI.RingTheory.CommonField
