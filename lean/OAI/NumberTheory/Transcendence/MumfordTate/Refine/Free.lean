module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! # Support of elements in a free abelian group and maps -/

@[expose] public section
noncomputable section

namespace FreeAbelianGroup
variable {X Y : Type*}

lemma sum_support (a : FreeAbelianGroup X) :
    ∑ x ∈ a.support, coeff x a • of x = a := by
  exact Finsupp.toFreeAbelianGroup_toFinsupp a

lemma coeff_ext {a b : FreeAbelianGroup X} (h : ∀ x, coeff x a = coeff x b) : a = b :=
  (equivFinsupp X).injective (Finsupp.ext h)

lemma coeff_of [DecidableEq X] (x x' : X) :
    coeff x (of x') = if x' = x then 1 else 0 := by
  simp [coeff, Finsupp.single_apply]

lemma coeff_map_of_injective {f : X → Y} (hf : Function.Injective f)
    (a : FreeAbelianGroup X) (x : X) :
    coeff (f x) (map f a) = coeff x a := by
  classical
  induction a using FreeAbelianGroup.induction_on <;> simp [*, coeff_of, map_of_apply, hf.eq_iff]

lemma map_injective {f : X → Y} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro a b e
  refine coeff_ext (fun x ↦ ?_)
  rw [← coeff_map_of_injective hf, ← coeff_map_of_injective hf b, e]

lemma of_mem_support_map (f : X → Y) (a : FreeAbelianGroup X) (y : Y)
    (hy : y ∈ (map f a).support) : ∃ x ∈ a.support, f x = y := by
  classical
  by_contra! hn
  apply (mem_support_iff ..).mp hy
  rw [← sum_support a, map_sum, map_sum]
  exact Finset.sum_eq_zero (fun x hx ↦ by simp [map_of_apply, coeff_of, hn x hx])

lemma mem_range_map (f : X → Y) (b : FreeAbelianGroup Y) :
    (∃ a, map f a = b) ↔ ∀ y ∈ b.support, ∃ x, f x = y := by
  constructor
  · rintro ⟨a,rfl⟩ y hy
    obtain ⟨x,_,e⟩ := of_mem_support_map f a y hy
    exact ⟨x,e⟩
  · intro h
    choose g hg using h
    refine ⟨∑ y ∈ b.support.attach, coeff y.val b • of (g y.val y.prop), ?_⟩
    simp_rw [map_sum, map_zsmul, map_of_apply, hg]
    exact (b.support.sum_attach (fun y ↦ coeff y b • of y)).trans (sum_support b)

end FreeAbelianGroup
