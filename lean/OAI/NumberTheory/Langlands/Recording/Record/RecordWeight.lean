module

public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.BiproShare

import OAI.NumberTheory.Langlands.Recording.Layers.LayersTotal
import OAI.NumberTheory.Langlands.AllLength
import Mathlib.Algebra.BigOperators.Field

/-! # Record weights -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record
open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] {I L S R : Type}
variable (X : S → C) (p : S → Equiv.Perm I) {A : Room I C}
  (P : A.PairLayers L) (r : Label S I L R)

/-- Relative length of one layer. -/
@[expose] def fraction (i j : I) (k : L) :=
  len C ((P i j).obj k) / len C (A.pair i j)

lemma fraction_nonneg (i j) (k) : 0 ≤ fraction P i j k :=
  div_nonneg ((len C).nonneg _) ((len C).nonneg _)

section
variable [Finite I] [Finite S] [Finite L]

/-- Total relative weight of a record. -/
@[expose] def weight (z : R) :=
  len C (bipro (out X p P r z)) / len C (bipro X ⊗ₒ A.slot)

lemma weight_nonneg (z : R) : 0 ≤ weight X p P r z :=
  div_nonneg ((len C).nonneg _) ((len C).nonneg _)

lemma weight_mul_share (z : R) (a : Fiber r z) :
    weight X p P r z * bipro.share (out X p P r z) a =
      len C (target X p P a.1) / len C (bipro X ⊗ₒ A.slot) := by
  rw [weight, div_mul_eq_mul_div, bipro.len_mul_share]


lemma weight_mul_sum_share (z : R) [Fintype (Fiber r z)] :
    weight X p P r z * ∑ a, bipro.share (out X p P r z) a =
      weight X p P r z := by
  simp_rw [Finset.mul_sum, weight_mul_share, ← Finset.sum_div]
  rw [weight, Length.apply_bipro]

end

variable [TensorMeasured C]

lemma sum_fraction [Fintype L] [LinearOrder L]
    (h : ∀ i j, (P i j).Valid) (ha : A.Pos) (i j : I) :
    ∑ k, fraction P i j k = 1 := by
  unfold fraction
  rw [← Finset.sum_div, (h i j).sum_len_obj]
  have : 0 < len C (A.pair i j) := by
    unfold Room.pair; rw [len_tObj]; exact mul_pos (ha.1 i) (ha.2 j)
  exact div_self this.ne'

variable [Fintype I]

@[expose] def chance (s : S) (l : I → L) :=
  ∏ i, fraction P i (p s i) (l i)

lemma sum_chance [Fintype L] [LinearOrder L] [DecidableEq I]
    (h : ∀ i j, (P i j).Valid) (ha : A.Pos) (s : S) :
    ∑ l, chance p P s l = 1 := by
  classical
  simpa [chance, sum_fraction P h ha] using
    (Fintype.prod_sum (fun i k => fraction P i (p s i) k)).symm

lemma target_mass [Finite S] (s : S) (l : I → L) :
    len C (target X p P (s,l)) / len C (bipro X ⊗ₒ A.slot) =
      bipro.share X s * chance p P s l := by
  rw [target, len_tObj, len_tAll, len_tObj, (len C).iso (A.pairUp (p s)), len_tAll,
    mul_div_mul_comm, ← Finset.prod_div_distrib]
  rfl

variable [Fintype R] [Fintype S] [Fintype L] [DecidableEq I]

lemma integrate [∀ z, Fintype (Fiber r z)] (f : R → S → (I → L) → ℝ) :
    ∑ z, weight X p P r z * ∑ a, bipro.share (out X p P r z) a * f z a.1.1 a.1.2 =
    ∑ s, bipro.share X s * ∑ l, chance p P s l * f (r s l) s l := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_prod_type']
  let e : (Σ z, Fiber r z) ≃ S × (I → L) :=
    Equiv.sigmaFiberEquiv (fun a : S × (I → L) => r a.1 a.2)
  apply Fintype.sum_equiv e
  rintro ⟨z,⟨⟨s,l⟩,h⟩⟩
  change r s l = z at h
  subst z
  rw [← mul_assoc, weight_mul_share, target_mass, mul_assoc]
  rfl


lemma integrate_record (f : R → ℝ) :
    ∑ z, weight X p P r z * f z =
    ∑ s, bipro.share X s * ∑ l, chance p P s l * f (r s l) := by
  let ft (z) : Fintype (Fiber r z) := Fintype.ofFinite _
  have := integrate X p P r (fun z _ _ => f z)
  simp_rw [← Finset.sum_mul, ← mul_assoc, weight_mul_sum_share] at this
  exact this

omit [DecidableEq I] in
lemma sum_weight [LinearOrder L]
    (h : ∀ i j, (P i j).Valid) (ha : A.Pos) (hx : 0 < len C (bipro X)) :
    ∑ z, weight X p P r z = 1 := by
  classical
  simpa [sum_chance p P h ha, bipro.sum_share hx] using
    integrate_record X p P r (fun _ => 1)

end OAI.NumberTheory.Langlands.Recording.Record
