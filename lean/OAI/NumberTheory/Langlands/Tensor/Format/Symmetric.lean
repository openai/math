module

public import OAI.NumberTheory.Langlands.Tensor.Format.Hist

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Legwise symmetry

Helpers for the directed product formula. An additive label function may
admit the same histogram averaging as a legwise additive one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X L : Type}
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

/-- The sum over a word is constant on each histogram sector. -/
structure Symmetric (F : Format X L) (f : L → A) : Prop where
  sum_eq : ∀ {ι : Type} [Fintype ι] {j k : ι → L}, k ∈ F.sector j → ∑ i, f (k i) = ∑ i, f (j i)

variable {F : Format X L}

theorem Symmetric.site (x : X) {f : L → A} (h : ∀ i j, F.eqAt x i j → f i = f j) :
    F.Symmetric f := by
  constructor
  intro ι _ j k hk
  obtain ⟨e, he⟩ := hk x
  exact Fintype.sum_equiv e _ _ fun i => h _ _ (he i)

theorem Symmetric.const (a : A) : F.Symmetric (fun _ => a) :=
  ⟨fun _ ↦ rfl⟩

theorem Symmetric.zero : F.Symmetric (fun _ => (0 : A)) :=
  .const _

theorem Symmetric.add {f g : L → A} (hf : F.Symmetric f) (hg : F.Symmetric g) :
    F.Symmetric (fun i => f i + g i) := by
  constructor
  intro ι _ j k hk
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf.sum_eq hk, hg.sum_eq hk]

theorem Symmetric.sum {α : Type*} (s : Finset α) (f : α → L → A)
    (h : ∀ i ∈ s, F.Symmetric (f i)) :
    F.Symmetric (fun l => ∑ i ∈ s, f i l) := by
  constructor
  intro ι _ j k hk
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => (h i hi).sum_eq hk

theorem Symmetric.map {f : L → A} (hf : F.Symmetric f) (g : A →+ B) :
    F.Symmetric (fun i => g (f i)) := by
  constructor
  intro ι _ j k hk
  rw [← map_sum, ← map_sum, hf.sum_eq hk]

theorem Symmetric.neg {A : Type*} [AddCommGroup A] {f : L → A} (hf : F.Symmetric f) :
    F.Symmetric (fun i => -f i) := by
  constructor
  intro ι _ j k hk
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, hf.sum_eq hk]

theorem Symmetric.comp {f : L → A} (hf : F.Symmetric f) {Y K : Type} (g : K → L)
    {G : Format Y K} (h : ∀ x, ∃ y, ∀ i j, G.eqAt y i j → F.eqAt x (g i) (g j)) :
    G.Symmetric (fun i => f (g i)) := by
  constructor
  intro ι _ j k hk
  apply hf.sum_eq (j := g ∘ j) (k := g ∘ k)
  intro x
  obtain ⟨y, hy⟩ := h x
  obtain ⟨e, he⟩ := hk y
  exact ⟨e, fun i => hy _ _ (he i)⟩

theorem LocalSum.symmetric {f : L → ℝ} (hf : F.LocalSum f) :
    F.Symmetric f := by
  constructor
  intro ι _ j k hk
  simpa [finsum_eq_sum_of_fintype] using hf.sum_eq hk

end OAI.NumberTheory.Langlands.Tensor.Format
