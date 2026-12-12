module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import Mathlib.Algebra.Polynomial.Eval.Defs
import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting preimages on the line

For the fixed-curve argument (Main 5253ff). Start with an arbitrary
nonconstant function x on the curve. Postcompose with a marked Belyi
polynomial f whose finite preimage of 0, 1 contains the desired finite
list and has size at most deg f + 1. Adding ∞ gives a list of values
of x we can feed to the weak Hurwitz inequality for x. We obtain the
needed bound on extra marks, without needing linear equivalence of
canonical divisors or the full Hurwitz formula.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open Polynomial

private theorem prepare (s : Finset (Option K)) :
    ∃ (f : K[X]) (t : Finset (Option K)),
      0 < f.natDegree ∧ s ⊆ t ∧ t.card ≤ f.natDegree + 2 ∧
      ∀ a, a ∈ t ↔ Option.map (fun x => f.eval x) a ∈ ({some 0, some 1, none} : Set _) := by
  classical
  obtain ⟨f, hf, t, hsub, hcard, h⟩ := exists_belyi_small s.eraseNone
  refine ⟨f, t.insertNone, hf, ?_, ?_, ?_⟩
  · rintro (_ | a) ha
    · simp
    · simpa using (hsub (by simpa using ha : a ∈ s.eraseNone))
  · simpa using Nat.add_le_add_right hcard 1
  · rintro (_ | a) <;> simp [h]

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]

public theorem counted_pullback {x : F} (hx : Nonconstant x)
    (h₂ : ∀ a, (fiber x a).ncard ≤ fdeg x)
    {S : Set (Place F)} (hS : S.Finite) :
    ∃ f : K[X], 0 < f.natDegree ∧
      let U : Set (Place F) := {P | Option.map (fun t => f.eval t) (P.value x) ∈
        ({some 0, some 1, none} : Set _)}
      S ⊆ U ∧
      (U.ncard : ℤ) ≤ (f.natDegree : ℤ) * fdeg x - (2 * (genus F : ℤ) - 2) := by
  classical
  obtain ⟨s, hs⟩ := hurwitz hx
  obtain ⟨f, t, hf, ht, ht', ht''⟩ := prepare
    (s ∪ hS.toFinset.image (fun P => P.value x))
  refine ⟨f, hf, ?_⟩
  intro U
  refine ⟨fun P hP => (ht'' _).mp (ht (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hP)))), ?_⟩
  have hle : s ⊆ t := Finset.Subset.trans Finset.subset_union_left ht
  replace hs := hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hle fun a _ _ =>
    sub_nonneg.mpr (Int.ofNat_le.mpr (h₂ _)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hmul := Nat.mul_le_mul_right (fdeg x) ht'
  replace hmul := Int.ofNat_le.mpr hmul
  push_cast at hmul
  have he : U = ⋃ a ∈ t, fiber x a := by ext; simp [fiber, U, ht'']
  apply le_trans (b := ∑ a ∈ t, ((fiber x a).ncard : ℤ))
  · rw [he]
    exact_mod_cast t.set_ncard_biUnion_le (fiber x)
  · linear_combination hs + hmul

end OAI.NumberTheory.Vojta.Unbounded.Four
