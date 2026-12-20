module

public import OAI.RingTheory.CommonField.Principal
public import OAI.RingTheory.CommonField.Ideal
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite generation over a subalgebra

`FinitelyGenerated A M` means that the span of `M` over `A` is finitely generated.
We identify this condition with `Submodule.FG` and deduce that finite generators
can always be chosen in `M`. Over a Noetherian coefficient ring, the condition
passes to subspaces.
-/

@[expose] public section

open scoped Pointwise

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M N : Submodule k K} {s t : Set K} {x y : K}

variable {ι : Type*} {u : Finset ι} {F : ι → Submodule k K}

/-! ### Basic operations -/

lemma finitelyGenerated_congr (h : extendSpan A M = extendSpan A N) :
    FinitelyGenerated A M ↔ FinitelyGenerated A N := by
  rw [FinitelyGenerated, FinitelyGenerated, h]

lemma FinitelyGenerated.extend (h : FinitelyGenerated A M) (hle : A ≤ B) :
    FinitelyGenerated B M := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨s, hs, by rw [← extendSpan_trans hle, hs', extendSpan_ringSpan hle]⟩

lemma finitelyGenerated_extendSpan (h : A ≤ B) :
    FinitelyGenerated B (extendSpan A M) ↔ FinitelyGenerated B M :=
  finitelyGenerated_congr (extendSpan_trans h _)

lemma finitelyGenerated_span (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (Submodule.span k s) :=
  ⟨s, hs, rfl⟩

lemma finitelyGenerated_ringSpan (A : Subalgebra k K) (hs : s.Finite) :
    FinitelyGenerated A (ringSpan A s) :=
  ⟨s, hs, (stable_ringSpan A s).eq⟩

lemma finitelyGenerated_zero (A : Subalgebra k K) : FinitelyGenerated A 0 :=
  (principal_zero A).finitelyGenerated

lemma finitelyGenerated_one (A : Subalgebra k K) : FinitelyGenerated A 1 :=
  (principal_one A).finitelyGenerated

lemma finitelyGenerated_self (A : Subalgebra k K) : FinitelyGenerated A A.toSubmodule :=
  (unitSpan_self A).principal.finitelyGenerated

lemma finitelyGenerated_principalSpan (A : Subalgebra k K) (x : K) :
    FinitelyGenerated A (principalSpan A x) :=
  (principal_principalSpan A x).finitelyGenerated

lemma FinitelyGenerated.mul (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M * N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s * t, hs.mul ht, by rw [extendSpan_mul, hs', ht', ringSpan_mul]⟩

lemma FinitelyGenerated.pow (h : FinitelyGenerated A M) (n : ℕ) : FinitelyGenerated A (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact finitelyGenerated_one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma FinitelyGenerated.prod (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∏ i ∈ u, F i) :=
  Finset.prod_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.mul)
    (finitelyGenerated_one _) h

lemma FinitelyGenerated.sup (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M ⊔ N) := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨t, ht, ht'⟩ := h'
  exact ⟨s ∪ t, hs.union ht, by rw [extendSpan_sup, hs', ht', ringSpan_union]⟩

lemma FinitelyGenerated.iSup {α : Sort*} [Finite α] {F : α → Submodule k K}
    (h : ∀ i, FinitelyGenerated A (F i)) : FinitelyGenerated A (⨆ i, F i) := by
  choose s hs hs' using h
  exact ⟨⋃ i, s i, Set.finite_iUnion hs, by rw [extendSpan_iSup, ringSpan_iUnion]; exact iSup_congr hs'⟩

lemma FinitelyGenerated.add (h : FinitelyGenerated A M) (h' : FinitelyGenerated A N) :
    FinitelyGenerated A (M + N) := h.sup h'

lemma FinitelyGenerated.sum (h : ∀ i ∈ u, FinitelyGenerated A (F i)) :
    FinitelyGenerated A (∑ i ∈ u, F i) :=
  Finset.sum_induction F (FinitelyGenerated A) (fun _ _ => FinitelyGenerated.add)
    (finitelyGenerated_zero _) h

/-! ### Generators and compactness -/

lemma finitelyGenerated_iff_fg : FinitelyGenerated A M ↔ (Submodule.span A (M : Set K)).FG := by
  rw [FinitelyGenerated, Submodule.fg_def]
  simp only [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

lemma FinitelyGenerated.fg (h : FinitelyGenerated A M) : (Submodule.span A (M : Set K)).FG :=
  finitelyGenerated_iff_fg.mp h

/-- Any generating set for a finitely generated span contains a finite generating subset. -/
lemma FinitelyGenerated.exists_subset (h : FinitelyGenerated A M)
    (hs : extendSpan A M = ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ extendSpan A M = ringSpan A t := by
  have hfg := h.fg
  rw [extendSpan_eq, ringSpan_eq, Submodule.restrictScalars_inj] at hs
  rw [hs, Submodule.fg_span_iff_fg_span_finset_subset] at hfg
  obtain ⟨t, ht, ht'⟩ := hfg
  exact ⟨t, ht, t.finite_toSet, by rw [extendSpan_eq, ringSpan_eq, hs, ht']⟩

lemma FinitelyGenerated.exists_generators (h : FinitelyGenerated A M) :
    ∃ s ⊆ (M : Set K), s.Finite ∧ extendSpan A M = ringSpan A s :=
  h.exists_subset (ringSpan_coe A M).symm

/-- A finitely generated span contained in a sum of spans lies in a finite subsum. -/
lemma FinitelyGenerated.exists_finset_of_le_iSup (h : FinitelyGenerated A M)
    (hle : extendSpan A M ≤ ⨆ i, extendSpan A (F i)) :
    ∃ s : Finset ι, extendSpan A M ≤ ⨆ i ∈ s, extendSpan A (F i) := by
  simp only [extendSpan_eq, ← Submodule.restrictScalars_iSup,
    Submodule.restrictScalars_le] at hle ⊢
  exact ((Submodule.fg_iff_compact _).mp h.fg).exists_finset_of_le_iSup _ hle

lemma mem_ringSpan_finite (hx : x ∈ ringSpan A s) :
    ∃ t ⊆ s, t.Finite ∧ x ∈ ringSpan A t := by
  obtain ⟨t, ht, ht'⟩ := Submodule.mem_span_finite_of_mem_span (mem_ringSpan_iff.mp hx)
  exact ⟨t, ht, t.finite_toSet, mem_ringSpan_iff.mpr ht'⟩

lemma ideal_fg_iff (h : M ≤ A.toSubmodule) : (ideal A M).FG ↔ FinitelyGenerated A M := by
  change Submodule.FG (ideal A M) ↔ _
  rw [Submodule.fg_def]
  constructor
  · rintro ⟨s, hs, hs'⟩
    exact ⟨_, hs.image _, (ideal_eq_span_iff h s).mp hs'.symm⟩
  · rintro ⟨s, hs, hs'⟩
    have hsub : s ⊆ A := (stable_self A).ringSpan_le.mp (hs' ▸ extendSpan_le_self.mpr h)
    refine ⟨_, hs.preimage Subtype.val_injective.injOn, ?_⟩
    rw [← ideal_extendSpan (le_refl A), hs', ideal_ringSpan hsub]

lemma finitelyGenerated_ofIdeal {I : Ideal A} : FinitelyGenerated A (ofIdeal I) ↔ I.FG := by
  rw [← ideal_fg_iff (ofIdeal_le I), ideal_ofIdeal]

/-! ### Noetherian rings -/

section

variable [IsNoetherianRing A]

lemma FinitelyGenerated.of_le_extendSpan (h : FinitelyGenerated A M) (hle : N ≤ extendSpan A M) :
    FinitelyGenerated A N := by
  rw [← extendSpan_le_extendSpan, extendSpan_eq, extendSpan_eq, Submodule.restrictScalars_le] at hle
  exact finitelyGenerated_iff_fg.mpr (h.fg.of_le hle)

lemma FinitelyGenerated.of_le (h : FinitelyGenerated A M) (hle : N ≤ M) : FinitelyGenerated A N :=
  h.of_le_extendSpan (hle.trans (le_extendSpan A M))

lemma finitelyGenerated_of_le (h : M ≤ A.toSubmodule) : FinitelyGenerated A M :=
  (finitelyGenerated_self A).of_le h

lemma FinitelyGenerated.div (h : FinitelyGenerated A M) (hne : N ≠ 0) :
    FinitelyGenerated A (M / N) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  apply (h.mul (principal_span_singleton A x⁻¹).finitelyGenerated).of_le
  intro y hy
  exact Submodule.mem_mul_span_singleton.mpr
    ⟨_, Submodule.mem_div_iff_forall_mul_mem.mp hy x hx, mul_inv_cancel_right₀ hx0 y⟩

end

end OAI.RingTheory.CommonField
