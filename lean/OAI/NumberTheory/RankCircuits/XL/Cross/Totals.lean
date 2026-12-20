module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Function

variable {I J M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Finite support, with this total. -/
structure Totals (f : I → M) (a : M) : Prop where
  finite : HasFiniteSupport f
  eq : ∑ᶠ i, f i = a

namespace Totals

variable {f g : I → M} {a b : M}

theorem of_finite (h : HasFiniteSupport f) : Totals f (∑ᶠ i, f i) := ⟨h, rfl⟩

theorem unique (h : Totals f a) (k : Totals f b) : a = b :=
  h.eq.symm.trans k.eq

theorem congr (h : Totals f a) (e : ∀ i, f i = g i) : Totals g a :=
  funext e ▸ h

theorem via (h : Totals f a) (e : ∀ i, f i = g i) (s : a = b) : Totals g b :=
  s ▸ h.congr e

theorem match_of (h : Totals f a) (k : Totals g b)
    (e : ∀ i, f i = g i) : a = b :=
  (h.congr e).unique k

theorem on_finset (f : I → M) (s : Finset I)
    (hs : ∀ i, f i ≠ 0 → i ∈ s) :
    Totals f (∑ i ∈ s, f i) :=
  ⟨s.finite_toSet.subset hs, finsum_eq_sum_of_support_subset f hs⟩

theorem zero : Totals (fun _ : I => (0 : M)) 0 := by
  simpa using on_finset (fun _ : I => (0 : M)) ∅ (by simp)

theorem add (h : Totals f a) (k : Totals g b) :
    Totals (fun i => f i + g i) (a + b) :=
  ⟨h.finite.add k.finite, (finsum_add_distrib h.finite k.finite).trans (congrArg₂ _ h.eq k.eq)⟩

theorem sub (h : Totals f a) (k : Totals g b) :
    Totals (fun i => f i - g i) (a - b) :=
  ⟨h.finite.sub k.finite, (finsum_sub_distrib h.finite k.finite).trans (congrArg₂ _ h.eq k.eq)⟩

theorem map (h : Totals f a)
    {G : Type*} [FunLike G M N] [AddMonoidHomClass G M N] (u : G) :
    Totals (fun i => u (f i)) (u a) :=
  ⟨h.finite.comp (map_zero u), (map_finsum u h.finite).symm.trans (congrArg u h.eq)⟩

theorem sum [Fintype J] {v : J → I → M} {w : J → M}
    (h : ∀ j, Totals (v j) (w j)) :
    Totals (fun i => ∑ j, v j i) (∑ j, w j) := by
  classical
  induction Finset.univ (α := J) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

theorem equiv (h : Totals f a) (e : J ≃ I) :
    Totals (fun j => f (e j)) a :=
  ⟨Set.Finite.preimage e.injective.injOn h.finite,
    (finsum_eq_of_bijective e e.bijective (fun _ => rfl)).trans h.eq⟩

/-- Re-index, inserting zeroes. -/
theorem push (h : Totals f a) (u : I → J) (hu : Injective u) {v : J → M}
    (e : ∀ i, f i = v (u i))
    (cover : ∀ j, v j ≠ 0 → ∃ i, u i = j) :
    Totals v a := by
  have hc : support v ⊆ Set.range u := cover
  constructor
  · apply (Set.Finite.image u h.finite).subset
    intro j hj
    obtain ⟨i, rfl⟩ := hc hj
    exact ⟨i, show f i ≠ 0 by rw [e]; exact hj, rfl⟩
  · rw [← finsum_mem_support v, ← Set.inter_eq_self_of_subset_right hc,
      finsum_mem_inter_support, finsum_mem_range hu]
    exact (h.congr e).eq

end Totals

end OAI.NumberTheory.RankCircuits.XL.Cross
