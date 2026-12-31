module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exterior power identity for placement

Select the level maximizing (distance × log wire dimension minus level × target cost).
The wires of the adjacent levels therefore obey the desired cost bounds with no error;
empty levels correspond to absent summands.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Placement

open Finset

open Classical in
/-- Split an identity matrix with controlled intermediate dimensions. -/
public structure Split (ι : Type) (d c : ℝ) where
  R : Type
  P : Type
  M : Type
  [ftR : Fintype R]
  [nonempty : Nonempty R]
  [ftP : Fintype P]
  [ftM : Fintype M]
  C : ι → R → P → ℤ
  D : ι → R → M → ℤ
  identity (i j : ι) (a b : R) :
    (∑ p, C i a p * C j b p) + (∑ m, D j a m * D i b m) =
      if i = j ∧ a = b then 1 else 0
  plus : Nonempty P → d * Real.log (Nat.card P) ≤ d * Real.log (Nat.card R) + c
  minus : Nonempty M → d * Real.log (Nat.card M) ≤ d * Real.log (Nat.card R) - c

attribute [instance] Split.ftR Split.nonempty Split.ftP Split.ftM

variable {ι : Type} [LinearOrder ι]

def s (i : ι) (a : Finset ι) : ℤ := (-1) ^ #{j ∈ a | j < i}

@[simp] lemma s_self (i : ι) (a) : s i a * s i a = 1 := by
  simp [s, ← mul_pow]

lemma s_insert (i j : ι) (a) (h : i ∉ a) :
    s j (insert i a) = if i < j then -s j a else s j a := by
  have : i ∉ {k ∈ a | k < j} := by simp [h]
  unfold s
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem this, pow_succ, mul_neg_one]
  · rfl

lemma s_erase (i j : ι) (a) (h : i ∈ a) :
    s j (a.erase i) = if i < j then -s j a else s j a := by
  have H := s_insert i j (a.erase i) (notMem_erase _ _)
  rw [insert_erase h] at H
  rw [H]
  split <;> simp

def add (i : ι) (a b : Finset ι) : ℤ :=
  if i ∉ a ∧ b = insert i a then s i a else 0

def del (i : ι) (a b : Finset ι) : ℤ :=
  if i ∈ a ∧ b = a.erase i then s i a else 0

lemma rev (i : ι) (a b) : add i b a = del i a b := by
  unfold add del
  have : i ∉ b ∧ a = insert i b ↔ i ∈ a ∧ b = a.erase i :=
    ⟨by rintro ⟨h, rfl⟩; exact ⟨mem_insert_self .., (erase_insert h).symm⟩,
     by rintro ⟨h, rfl⟩; exact ⟨notMem_erase _ _, (insert_erase h).symm⟩⟩
  simp only [this]; split
  · next h =>
      rw [h.2, s_erase i i a h.1, ite_eq_right (lt_irrefl _)]
  · rfl

lemma comm (i j : ι) (a b : Finset ι) :
    (if i ∉ a then s i a * del j (insert i a) b else 0) +
    (if j ∈ a then s j a * add i (a.erase j) b else 0) =
      if i = j ∧ a = b then 1 else 0 := by
  obtain rfl | h := eq_or_ne i j
  · by_cases hi : i ∈ a
    · simp [hi, add, insert_erase hi, s_erase i i a hi, eq_comm (a := b), mul_ite]
    · simp [hi, del, erase_insert hi, s_insert i i a hi, eq_comm (a := b), mul_ite]
  simp only [add, del, mem_insert, mem_erase, ne_eq, h, h.symm, not_false_eq_true, false_or,
    true_and, false_and, ite_false, erase_insert_of_ne h]
  by_cases hi : i ∈ a
  · simp [hi]
  by_cases hj : j ∈ a
  · rw [s_insert _ _ _ hi, s_erase _ _ _ hj]
    by_cases hb : b = insert i (a.erase j)
    · rcases h.lt_or_gt with hl | hl <;>
        simp [hl, not_lt_of_ge hl.le, hi, hj, hb, mul_comm]
    · simp [hb]
  · simp [hj]

abbrev Level (ι : Type) (k : ℤ) := {a : Finset ι // (#a : ℤ) = k}

variable [Fintype ι] {k : ℤ}

lemma plus (i j : ι) (a b : Level ι k) :
    ∑ p : Level ι (k+1), add i a p * add j b p =
      if i ∉ a.val then s i a * del j (insert i a.val) b else 0 := by
  split
  · next h =>
      rw [Fintype.sum_eq_single (⟨insert i a.val, by
        rw [card_insert_of_notMem h, Nat.cast_add, a.property, Nat.cast_one]⟩ :
        Level ι (k+1))]
      · rw [rev j]
        simp [add, h]
      · intro p hp
        have : p.val ≠ insert i a.val := fun e => hp (Subtype.ext e)
        simp [add, this]
  · next h => simp [add, h]

lemma minus (i j : ι) (a b : Level ι k) :
    ∑ m : Level ι (k-1), del j a m * del i b m =
      if j ∈ a.val then s j a * add i (a.val.erase j) b else 0 := by
  split
  · next h =>
      rw [Fintype.sum_eq_single (⟨a.val.erase j, by
        rw [card_erase_of_mem h, Nat.cast_sub (card_pos.mpr ⟨_,h⟩),
          a.property, Nat.cast_one]⟩ : Level ι (k-1))]
      · rw [← rev i]
        simp [del, h]
      · intro m hm
        have : m.val ≠ a.val.erase j := fun e => hm (Subtype.ext e)
        simp [del, this]
  · next h => simp [del, h]

public theorem exists_split (ι : Type) [Finite ι] (d c : ℝ) :
    Nonempty (Split ι d c) := by
  let := Fintype.ofFinite ι
  let := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  let f (k : ℤ) := d * Real.log (Nat.card (Level ι k)) - k * c
  obtain ⟨a, ha⟩ := Finite.exists_max (fun a : Finset ι => f #a)
  let k : ℤ := #a
  have best (l) (h : Nonempty (Level ι l)) : f l ≤ f k := by
    obtain ⟨b, rfl⟩ := h.some
    exact ha b
  refine ⟨{
    R := Level ι k
    P := Level ι (k+1)
    M := Level ι (k-1)
    nonempty := ⟨⟨a,rfl⟩⟩
    C := fun i x p => add i x p
    D := fun i x m => del i x m
    identity := ?_
    plus := ?_
    minus := ?_
  }⟩
  · intro i j x y
    rw [plus, minus, comm]
    simp only [Subtype.val_inj]
    congr 1
  · intro h
    specialize best _ h
    unfold f at best
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul] at best
    linarith
  · intro h
    specialize best _ h
    unfold f at best
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul] at best
    linarith

end OAI.NumberTheory.Langlands.Tensor.Placement
