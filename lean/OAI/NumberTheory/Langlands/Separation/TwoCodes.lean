module

public import OAI.NumberTheory.Langlands.Separation.Words
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Two distance-separated indexings

Use the elementary graph packing argument: if maximum closed degree
squared is less than half the vertex count, one can relabel the graph
to totally avoid its own edges. This replaces Wozencraft; we just need
existence, not computational features.
-/

namespace OAI.NumberTheory.Langlands.Separation

open Finset

private theorem pack_graph {V : Type*} [Fintype V] (s : V → Finset V)
    (hr : ∀ x, x ∈ s x) (hs : ∀ x y, y ∈ s x → x ∈ s y)
    {d : ℕ} (hd : ∀ x, (s x).card ≤ d)
    (hN : d*d + d*d < Fintype.card V) :
    ∃ p : Equiv.Perm V, ∀ x y, y ∈ s x → p y ∈ s (p x) → x = y := by
  classical
  let bad (p : Equiv.Perm V) x y := x ≠ y ∧ y ∈ s x ∧ p y ∈ s (p x)
  let cost p := univ.filter fun x => ∃ y, bad p x y
  obtain ⟨p, -, hmin⟩ := WellFounded.has_min
    (measure (fun p => (cost p).card)).wf Set.univ Set.univ_nonempty
  refine ⟨p, fun x y hy hy' => ?_⟩
  by_contra hn
  let a := (s x).biUnion (fun i => (s (p i)).image p.symm)
  let b := (s (p x)).biUnion (fun i => s (p.symm i))
  have ha : a.card ≤ d*d :=
    (card_biUnion_le_card_mul _ _ d (fun i _ => card_image_le.trans (hd _))).trans
      (Nat.mul_le_mul_right d (hd x))
  have hb : b.card ≤ d*d :=
    (card_biUnion_le_card_mul _ _ d (fun i _ => hd _)).trans (Nat.mul_le_mul_right d (hd _))
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (a ∪ b).card < (univ : Finset V).card from
      (card_union_le ..).trans_lt ((Nat.add_le_add ha hb).trans_lt (by simpa)))
  have h₁ (i) (hi : i ∈ s x) : p i ∉ s (p z) := fun h =>
    hz (mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_image.mpr
      ⟨p z, hs _ _ h, p.symm_apply_apply _⟩⟩))
  have h₂ (i) (hi : i ∈ s z) : p i ∉ s (p x) := fun h =>
    hz (mem_union_right _ (mem_biUnion.mpr ⟨p i, h, by simpa using hs z i hi⟩))
  have hz' : z ∉ s x := fun h => h₁ z h (hr _)
  let q := (Equiv.swap x z).trans p
  have nx j : ¬ bad q x j := by
    rintro ⟨hne, h1, h2⟩
    have hj : j ≠ z := by rintro rfl; exact hz' h1
    exact h₁ j h1 (by simpa [q, Equiv.swap_apply_of_ne_of_ne hne.symm hj] using h2)
  have nz j : ¬ bad q z j := by
    rintro ⟨hne, h1, h2⟩
    have hj : j ≠ x := by rintro rfl; exact hz' (hs _ _ h1)
    exact h₂ j h1 (by simpa [q, Equiv.swap_apply_of_ne_of_ne hj hne.symm] using h2)
  have same i j (h : bad q i j) : q i = p i := by
    rw [show q i = p (Equiv.swap x z i) from rfl, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact nx j h
    · rintro rfl; exact nz j h
  refine hmin q trivial (card_lt_card (show cost q ⊂ cost p from ⟨?_, ?_⟩))
  · intro i hi
    obtain ⟨u, j, h⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨u, j, h.1, h.2.1, ?_⟩
    rw [← same i j h, ← same j i ⟨h.1.symm, hs _ _ h.2.1, hs _ _ h.2.2⟩]
    exact h.2.2
  · intro h
    have hx : x ∈ cost p := mem_filter.mpr ⟨mem_univ _, y, hn, hy, hy'⟩
    obtain ⟨-, j, bad⟩ := mem_filter.mp (h hx)
    exact nx j bad

variable {X R : Type} [Fintype X] [Fintype R] {L : ℕ} (f : X ≃ (R → Bits L))

@[expose] public def misses (x y : X) : ℕ := #{i | f x i ≠ f y i}

private theorem ball_bound (x : X) (k : ℕ) :
    #{y | misses f x y ≤ k} ≤ 2^(Fintype.card R + L*k) := by
  classical
  let s : Finset (Finset R) := {a : Finset R | a.card ≤ k}
  let patch (a : Finset R) (p : a → Bits L) := f.symm fun i =>
    if h : i ∈ a then p ⟨i, h⟩ else f x i
  let t (a : Finset R) := univ.image (patch a)
  have ht (a) (ha : a ∈ s) : (t a).card ≤ 2^(L*k) := by
    have ha' : a.card ≤ k := (mem_filter.mp ha).2
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, card_bits, Fintype.card_coe, ← pow_mul]
    gcongr
  calc
    _ ≤ (s.biUnion t).card := card_le_card (by
      intro y hy
      let a : Finset R := {i | f x i ≠ f y i}
      have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
      refine mem_biUnion.mpr ⟨a, ha, mem_image.mpr ⟨fun i => f y i, mem_univ _, ?_⟩⟩
      apply f.injective
      funext i
      simp only [patch, Equiv.apply_symm_apply]
      split
      · rfl
      · rename_i h; simpa [a] using h)
    _ ≤ s.card * 2^(L*k) := card_biUnion_le_card_mul _ _ _ ht
    _ ≤ _ := by
      have h : s.card ≤ 2^Fintype.card R := by simpa using card_le_univ s
      rw [pow_add]; gcongr

set_option backward.isDefEq.respectTransparency.types false in
public theorem two_codes [Nonempty R] (hL : 8 ≤ L) :
    ∃ p : Equiv.Perm X, ∀ x y, x ≠ y →
      Fintype.card R ≤ 4 * (misses f x y + misses f (p x) (p y)) := by
  classical
  let r := Fintype.card R
  have hr : 0 < r := Fintype.card_pos
  let k := r / 4
  let n := r + L*k
  let s x : Finset X := {y | misses f x y ≤ k}
  have hs x y : y ∈ s x → x ∈ s y := by
    simp only [s, mem_filter, mem_univ, misses, ne_comm (a := f x _)]
    exact id
  have hN : 2^n * 2^n + 2^n * 2^n < Fintype.card X := by
    rw [← pow_add, ← mul_two, ← pow_succ, Fintype.card_congr f, Fintype.card_fun,
      card_bits, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    change n+n+1 < L*r
    unfold n
    linarith [Nat.mul_le_mul_right r hL,
      Nat.mul_le_mul_left L (show 4*k ≤ r by omega)]
  obtain ⟨p, hp⟩ := pack_graph s (by simp [s, misses]) hs (fun x => ball_bound f x k) hN
  refine ⟨p, fun x y hn => ?_⟩
  by_contra! h
  refine hn (hp x y ?_ ?_) <;> apply mem_filter.mpr <;> exact ⟨mem_univ _, by omega⟩

end OAI.NumberTheory.Langlands.Separation
