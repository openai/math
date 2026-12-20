module

public import OAI.NumberTheory.ShaAV.Polar.Minor

/-!
# Columns of function values

For the index bound we will sample homogeneous forms on varying sets.
We keep track of which subfamilies have linearly independent values; this
can equally be detected by nonvanishing of ordinary determinants. Once a
maximal independent subfamily is chosen, every sampled column is determined
by coefficients on this pivot set, and Cramer's rule computes the
coefficients via *any* invertible pivot minor.
-/

@[expose] public section
noncomputable section

namespace SAV.Index

open Module

variable {k V ι δ : Type*} [Field k]

variable [AddCommGroup V] [Module k V] (b : Basis ι k V)

/-- Independent subsets of a basis after evaluation. -/
def signature (ev : V →ₗ[k] δ → k) : Set (Set ι) :=
  {I | LinearIndepOn k (ev ∘ b) I}

/-- Determinant with sample points `s` as rows and vectors `v` as columns. -/
def minor [Fintype ι] [DecidableEq ι] (ev : V →ₗ[k] δ → k)
    (s : ι → δ) (v : ι → V) : k :=
  (Matrix.of fun i j => ev (v j) (s i)).det

/-- Independence can be witnessed on a finite sample. -/
lemma mem_signature {ev : V →ₗ[k] δ → k} {I : Set ι} [Fintype I] [DecidableEq I] :
    I ∈ signature b ev ↔
      ∃ s : I → δ, minor ev s (I.restrict b) ≠ 0 :=
  Polar.eval_minor_test _

/-- On a maximal independent subset we can express all evaluated columns.
Knowing these coefficients determines the kernel of the evaluation map. -/
lemma exists_coeff {ev : V →ₗ[k] δ → k} {I : Set ι} [Fintype I]
    (hI : Maximal (· ∈ signature b ev) I) (f : V) :
    ∃ q : I → k, (∑ i, q i • ev (b i)) = ev f ∧ (q = 0 ↔ ev f = 0) := by
  set v := ev ∘ b
  have indep : LinearIndepOn k v I := hI.1
  have all : ⊤ ≤ (Submodule.span k (v '' I)).comap ev := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change v i ∈ Submodule.span _ _
    by_contra hi
    exact hi (Submodule.subset_span (Set.mem_image_of_mem v
      (hI.2 (indep.insert hi) (Set.subset_insert _ _) (Set.mem_insert _ _))))
  have hf : ev f ∈ Submodule.span k (v '' I) := all Submodule.mem_top
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨q, hq⟩ := hf
  refine ⟨q, hq, ?_, fun h => funext (Fintype.linearIndependent_iff.mp indep q (hq.trans h))⟩
  rintro rfl
  rw [← hq]
  simp

/-- Transfer the independent sets to a second evaluation map when all sample
values on basis elements are transported by a field homomorphism. -/
lemma signature_subset {ev ev' : V →ₗ[k] δ → k} [Finite ι] (φ : k →+* k)
    (h : ∀ s, ∃ s', ∀ j, ev' (b j) s' = φ (ev (b j) s)) :
    signature b ev ⊆ signature b ev' := by
  classical
  intro I hI
  letI := Fintype.ofFinite I
  obtain ⟨s, hs⟩ := (mem_signature b).mp hI
  choose t ht using fun i => h (s i)
  refine (mem_signature b).mpr ⟨t, ?_⟩
  convert (map_ne_zero φ).mpr hs using 1
  unfold minor
  rw [φ.map_det]
  congr 1
  ext i j
  exact ht i j

/-- Read off one coefficient times a minor by replacing a column. -/
lemma minor_update [Fintype ι] [DecidableEq ι] {ev : V →ₗ[k] δ → k}
    (s : ι → δ) {v : ι → V} {q : ι → k} {f : V}
    (h : ∑ i, q i • ev (v i) = ev f) (j : ι) :
    minor ev s (Function.update v j f) = q j * minor ev s v := by
  unfold minor
  rw [← smul_eq_mul, ← Matrix.det_updateCol_sum]
  congr 1
  ext a i
  rw [Matrix.of_apply, Function.update_apply, Matrix.updateCol_apply]
  split
  · rw [← h, Finset.sum_apply]
    rfl
  · rfl

end SAV.Index
