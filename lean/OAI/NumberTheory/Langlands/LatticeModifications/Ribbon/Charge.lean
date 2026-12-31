module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Algebra
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

/-!
# Contact charge

Canonical panel expression for integrating contact coefficients on a stencil.
Slot order is arbitrary as the table is symmetric. For an exceptional stencil
use `V := W × ℝ`, slots at horizontal directions `(xi,0)` and `x=(w,z)`.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Finset Vol

variable {ι : Type*} [Fintype ι] {d : ℕ} {V : Type*}

def slots (e : ι → V) (a : ι → ℕ) : List V :=
  (Finset.univ.toList).flatMap fun i => List.replicate (a i) (e i)

def tooth (n k : ℕ) : ℝ :=
  (-1)^k * (n+1).multichoose k

variable [AddCommGroup V] [Module ℝ V]

def moment (n : ι → ℕ) (e : ι → V) (F : StencilForm d V) (x : V) (r : ℕ) (a : ι → ℕ) : ℝ :=
  ((r.factorial : ℝ)⁻¹ * ∏ i, tooth (n i) (a i)) *
    F.table (List.replicate r x ++ slots e a)

def charge (n : ι → ℕ) (speed : ι → ℝ)
    (e : ι → V) (F : StencilForm d V) (x : V) (j : ℝ) : ℝ := by
  classical
  exact expansion n d speed (moment n e F x) j


omit [AddCommGroup V] [Module ℝ V]

lemma slots_zero (e : ι → V) : slots e 0 = [] := by simp [slots]

lemma slots_map {Y : Type*} (f : V → Y) (e : ι → V) (a : ι → ℕ) :
    slots (fun i => f (e i)) a = (slots e a).map f := by
  simp [slots,List.map_flatMap]

lemma length_slots (e : ι → V) (a : ι → ℕ) :
    (slots e a).length = ∑ i, a i := by
  simp [slots,List.length_flatMap]

lemma prod_slots {R : Type*} [CommMonoid R] (e : ι → V) (f : V → R) (a : ι → ℕ) :
    ((slots e a).map f).prod = ∏ i, f (e i) ^ a i := by
  rw [← slots_map,slots,List.flatMap_def,List.prod_flatten]
  simp [Function.comp_def]

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
