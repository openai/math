module

public import OAI.NumberTheory.Langlands.Tensor.Format.IsBox.Box
public import OAI.NumberTheory.Langlands.Tensor.Format.Local
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Histogram sectors

The `sector` of an index-word consists of words matching its histograms
at every site. Matching is defined by a permutation witness at each site.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X α ι : Type}

/-- Sector of a word: same histogram at each site. -/
def sector (A : Format X α) (j : ι → α) : Set (ι → α) :=
  {k | ∀ x, ∃ e : Equiv.Perm ι, ∀ i, A.eqAt x (k i) (j (e i))}

variable {A : Format X α} {j k : ι → α}

@[simp] theorem mem_sector_self (A : Format X α) (j : ι → α) : j ∈ A.sector j :=
  fun x => ⟨Equiv.refl _, fun _ => A.eqAt_refl x _⟩

theorem mem_sector_symm (h : k ∈ A.sector j) : j ∈ A.sector k := by
  intro x
  obtain ⟨e, he⟩ := h x
  refine ⟨e.symm, fun i => ?_⟩
  simpa only [Equiv.apply_symm_apply] using eqAt_symm (he (e.symm i))

theorem mem_sector_trans {l : ι → α} (h : l ∈ A.sector k) (h' : k ∈ A.sector j) :
    l ∈ A.sector j := by
  intro x
  obtain ⟨e, he⟩ := h x
  obtain ⟨e', he'⟩ := h' x
  exact ⟨e.trans e', fun i => eqAt_trans (he i) (he' _)⟩

theorem sector_eq (h : k ∈ A.sector j) : A.sector k = A.sector j :=
  Set.ext fun _ => ⟨fun h' => mem_sector_trans h' h,
    fun h' => mem_sector_trans h' (mem_sector_symm h)⟩

variable [Finite ι]

theorem sector_isBox (A : Format X α) (j : ι → α) :
    (Format.pi fun _ : ι => A).IsBox (A.sector j) := by
  intro k hk x
  obtain ⟨l, hl, h⟩ := hk x
  obtain ⟨e, he⟩ := hl x
  exact ⟨e, fun i => eqAt_trans (h i) (he i)⟩

theorem LocalSum.sum_eq {σ} (hσ : A.LocalSum σ) (h : k ∈ A.sector j) :
    ∑ᶠ i, σ (k i) = ∑ᶠ i, σ (j i) := by
  induction hσ with
  | const => rfl
  | site x hx =>
    obtain ⟨e, he⟩ := h x
    exact finsum_eq_of_bijective e e.bijective (fun i => hx _ _ (he i))
  | add _ _ h₁ h₂ =>
    rw [finsum_add_distrib, finsum_add_distrib, h₁, h₂] <;> exact Set.toFinite _

end OAI.NumberTheory.Langlands.Tensor.Format
