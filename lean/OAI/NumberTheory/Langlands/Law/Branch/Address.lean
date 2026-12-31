module

public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Lexicographic orders in the binary cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Branch

abbrev Leaves (n : ℕ) := Fin n → Bool

variable {n : ℕ}

@[simp] theorem card_leaves : Fintype.card (Leaves n) = 2^n := by simp [Leaves]

/-- Flip one address bit. -/
def toggle (j : Fin n) : Equiv.Perm (Leaves n) :=
  let f y k := if k = j then !(y k) else y k
  have h : Function.Involutive f := by
    intro y; funext k; by_cases hk : k = j <;> simp [f,hk]
  ⟨f, f, h, h⟩

theorem toggle_apply (j : Fin n) (y : Leaves n) (k) :
    toggle j y k = if k = j then !(y k) else y k := rfl

@[simp] theorem toggle_bit (j : Fin n) (y : Leaves n) :
    toggle j y j = !(y j) := by simp [toggle_apply]

@[simp] theorem toggle_toggle (j : Fin n) (y : Leaves n) :
    toggle j (toggle j y) = y := (toggle j).symm_apply_apply y

@[instance_reducible] def order (n : ℕ) : LinearOrder (Leaves n) :=
  LinearOrder.lift' toLex toLex.injective

@[instance_reducible] def flipped (j : Fin n) : LinearOrder (Leaves n) :=
  LinearOrder.lift' (toLex ∘ toggle j) (toLex.injective.comp (toggle j).injective)

variable {x y : Leaves n} {j : Fin n}

theorem toggle_le (h : toLex x ≤ toLex y) (hb : y j ≤ x j) :
    toLex (toggle j x) ≤ toLex (toggle j y) := by
  rcases h.eq_or_lt with h | h
  · exact le_of_eq (by rw [toLex.injective h])
  obtain ⟨k,hk,hx⟩ := h
  have hne : k ≠ j := by rintro rfl; exact hb.not_gt hx
  apply le_of_lt
  refine ⟨k, fun l hl => ?_, ?_⟩
  · have h₀ : x l = y l := hk l hl
    simp [toggle_apply,h₀]
  · simpa [toggle_apply,hne] using hx

theorem prior_flip (h : (order n).le x y) (hb : y j ≤ x j) :
    (flipped j).le x y := toggle_le h hb

theorem prior_unflip (h : (flipped j).le x y) (hb : x j ≤ y j) :
    (order n).le x y := by
  change toLex (toggle j x) ≤ toLex (toggle j y) at h
  have hx : toggle j y j ≤ toggle j x j := by
    rw [toggle_bit,toggle_bit]
    revert hb
    cases x j <;> cases y j <;> decide
  change toLex x ≤ toLex y
  simpa using toggle_le h hx

theorem toggle_lt (hy : y j = true) : toLex (toggle j y) < toLex y := by
  refine ⟨j, fun k hk => ?_, ?_⟩
  · simp [toggle_apply,(show k < j from hk).ne]
  · simp [hy]


/-- Isolate one entry in a sum of upper maps, by reversing just that level. -/
theorem toggle_isolated (hy : y j = true) (l : Fin n) (hx : x l = true)
    (h₁ : (flipped j).le x y)
    (h₂ : (flipped j).le (toggle j y) (toggle l x)) :
    l = j ∧ x = y := by
  change toLex (toggle j x) ≤ toLex (toggle j y) at h₁
  change toLex (toggle j (toggle j y)) ≤ toLex (toggle j (toggle l x)) at h₂
  rw [toggle_toggle] at h₂
  have hlj : l = j := by
    by_contra hne
    have h₃ := toggle_le (j := j) (toggle_lt hx).le (by simp [toggle_apply,Ne.symm hne])
    exact (toggle_lt hy).not_ge ((h₂.trans h₃).trans h₁)
  subst l
  rw [toggle_toggle] at h₂
  have h₃ := toggle_le (j := j) h₂ (by simp [hx,hy])
  exact ⟨rfl, (toggle j).injective (toLex.injective (le_antisymm h₁ h₃))⟩


def node (j : Fin n) (y : Leaves n) : Lex (Leaves n) :=
  toLex fun k => if k < j then y k else false

@[simp] theorem node_toggle : node j (toggle j y) = node j y := by
  unfold node
  congr 1
  funext k
  split
  · simp [toggle_apply,(show k < j from ‹_›).ne]
  · rfl

theorem node_eq_iff :
    node j x = node j y ↔ ∀ k < j, x k = y k := by
  simp [node, funext_iff]
  apply forall_congr'
  intro k
  by_cases h : k < j <;> simp [h]

theorem node_mono (j) (h : (order n).le x y) :
    node j x ≤ node j y := by
  change toLex x ≤ toLex y at h
  rcases h.eq_or_lt with h | h
  · exact le_of_eq (by rw [toLex.injective h])
  obtain ⟨k,hk,hx⟩ := h
  rcases lt_or_ge k j with h | h
  · apply le_of_lt
    refine ⟨k, fun l hl => ?_, ?_⟩
    · simpa [node, lt_trans hl h] using hk l hl
    · simpa [node, h] using hx
  · exact le_of_eq (node_eq_iff.mpr fun l hl => hk l (hl.trans_le h))

theorem node_mono_flip (h : (flipped j).le x y) :
    node j x ≤ node j y := by
  rw [← node_toggle (y := x), ← node_toggle (y := y)]
  exact node_mono j h

end OAI.NumberTheory.Langlands.Law.Branch

