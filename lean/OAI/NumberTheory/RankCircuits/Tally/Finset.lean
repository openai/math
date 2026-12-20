module

public import OAI.NumberTheory.RankCircuits.Tally.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Tally on finsets

Includes exchange moving any summator out through a finite sum or expectation.
The finset expectation integration is for fields of characteristic zero
and nonempty finsets only: `[HasMember s]`, automatic on `univ` of nonempty type.
-/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tally
open Finset

variable {K : Type*} [Field K] {ι : Type*} {κ : Sort*}

instance sumSummator (s : Finset ι) : Summator (K := K) s.sum where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := s.card
  map_const x := by rw [sum_const, nsmul_eq_mul]
  map_add _ _ := sum_add_distrib
  map_mul _ {_} _ := (mul_sum ..).symm

instance sumEq (s : Finset ι) : Ascend (K := K) s.sum Eq where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} _ _ h := sum_congr rfl h

instance sumLe (s : Finset ι) [LinearOrder K] [IsStrictOrderedRing K] :
    Ascend (K := K) s.sum (· ≤ ·) where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} _ _ h := sum_le_sum h

instance sumLt (s : Finset ι) [LinearOrder K] [IsStrictOrderedRing K] :
    Ascend (K := K) s.sum (· < ·) where
  Along p := ∀ i ∈ s, p i
  Side := s.Nonempty
  surely h i _ := h i
  lift n {_ _} _ _ h := sum_lt_sum_of_nonempty n h

theorem Sums.sum (S : (κ → K) → K) [Summator S] (s : Finset ι)
    {f : ι → κ → K} {g : ι → K}
    (h : ∀ i ∈ s, Sums S (f i) (g i)) :
    Sums S (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Sums.zero S
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Sums.add S (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

instance exchangeSum (S : (κ → K) → K) [Summator S] (s : Finset ι) : Exchange S s.sum where
  Side _ := True
  swap _ h := by
    have cert := Sums.sum S s (fun i _ => Sums.self S _ (h i))
    exact ⟨cert.valid, cert.eq⟩

/-- Evidence of nonemptiness for `Finset.expect` summator support. -/
class HasMember (s : Finset ι) : Prop where
  nonempty : s.Nonempty

instance [Fintype ι] [Nonempty ι] : HasMember (univ : Finset ι) := ⟨univ_nonempty⟩

variable [CharZero K]

instance expectSummator (s : Finset ι) [hs : HasMember s] :
    Summator (K := K) s.expect where
  Valid _ := True
  valid_const _ := trivial
  valid_add _ _ := trivial
  valid_mul _ {_} _ := trivial
  mass := 1
  map_const x := by rw [expect_const hs.nonempty, one_mul]
  map_add _ _ := expect_add_distrib ..
  map_mul _ {_} _ := (mul_expect ..).symm

instance expectEq (s : Finset ι) [HasMember s] :
    Ascend (K := K) s.expect Eq where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} _ _ h := expect_congr rfl h

instance expectLe (s : Finset ι) [HasMember s] [LinearOrder K] [IsStrictOrderedRing K] :
    Ascend (K := K) s.expect (· ≤ ·) where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} _ _ h := expect_le_expect h

instance expectLt (s : Finset ι) [hs : HasMember s] [LinearOrder K] [IsStrictOrderedRing K] :
    Ascend (K := K) s.expect (· < ·) where
  Along p := ∀ i ∈ s, p i
  surely h i _ := h i
  lift _ {_ _} _ _ h := by
    obtain ⟨i,hi⟩ := hs.nonempty
    exact expect_lt_expect (fun j hj => (h j hj).le) ⟨i,hi,h i hi⟩

theorem Sums.expect (S : (κ → K) → K) [Summator S] (s : Finset ι)
    {f : ι → κ → K} {g : ι → K}
    (h : ∀ i ∈ s, Sums S (f i) (g i)) :
    Sums S (fun j => s.expect fun i => f i j) (s.expect g) := by
  simp only [Finset.expect_eq_sum_div_card]
  exact Sums.div S _ (Sums.sum S s h)

instance exchangeExpect (S : (κ → K) → K) [Summator S] (s : Finset ι) :
    Exchange S s.expect where
  Side _ := True
  swap _ h := by
    have cert := Sums.expect S s (fun i _ => Sums.self S _ (h i))
    exact ⟨cert.valid, cert.eq⟩

end OAI.NumberTheory.RankCircuits.Tally
