module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Code.Words

/-! Bounded advice making a digit comparison reversible. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real

namespace Code

/-- Triple of small integers; bound depends only on phase constant. -/
abbrev SmallInt (D : ℝ) :=
  Set.Icc (-⌈(D+8)^2⌉) (⌈(D+8)^2⌉)

abbrev Ticket (D : ℝ) :=
  SmallInt D × SmallInt D × SmallInt D

/-- Two readings become equivalent conditional on the ticket. -/
def Reversible {Ω : Type} (D : ℝ) (s t : Reading Ω) : Prop :=
  ∃ tag : Ω → Ticket D, ∀ x y, tag x = tag y →
    (s.part.same x y ↔ t.part.same x y)

variable {D : ℝ}

private theorem small (i : ℤ) (h : |(i : ℝ)| ≤ (D+8)^2) :
    i ∈ (SmallInt D : Set ℤ) := by
  have := abs_le.mp (h.trans (Int.le_ceil _))
  change -_ ≤ i ∧ i ≤ _
  exact_mod_cast this

private theorem ticket {Ω : Type} (hD : 1 ≤ D) (r : Ω → ℝ) (offset : ℤ → ℤ → ℝ)
    (h : ∀ x, ∃ i j : ℤ, |(i : ℝ)| ≤ D + 6 ∧ |(j : ℝ)| ≤ D + 6 ∧
      |r x - offset i j| ≤ D + 2) :
    ∃ tag : Ω → Ticket D, ∀ x y, tag x = tag y → |r x - r y| < D⁻¹ := by

  have hD' : 0 < D := by linarith
  have h6 : D + 6 ≤ (D+8)^2 := by nlinarith
  choose i j hi hj hr using h
  let z (x : Ω) := (r x - offset (i x) (j x)) * D
  have smallz (x) : |(⌊z x⌋ : ℝ)| ≤ (D+8)^2 := by
    have hb : |z x| ≤ (D+2)*D := by
      rw [show |z x| = _ from abs_mul _ _, abs_of_pos hD']
      gcongr
      exact hr x
    rw [abs_le] at hb ⊢
    constructor <;> linarith [Int.sub_one_lt_floor (z x), Int.floor_le (z x)]
  refine ⟨fun x => (⟨_, small _ ((hi x).trans h6)⟩, ⟨_, small _ ((hj x).trans h6)⟩,
    ⟨_, small _ (smallz x)⟩), ?_⟩
  intro x y hxy
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
  rw [← one_div, lt_div_iff₀ hD', ← abs_of_pos hD', ← abs_mul]
  have : (r x - r y) * D = z x - z y := by
    unfold z
    rw [hxy.1, hxy.2.1]
    ring
  rw [this, abs_lt]
  have : (⌊z x⌋ : ℝ) = ⌊z y⌋ := by exact_mod_cast hxy.2.2
  constructor <;>
    linarith [Int.floor_le (z x), Int.floor_le (z y), Int.sub_one_lt_floor (z x),
      Int.sub_one_lt_floor (z y)]


variable {K : ℕ} [NeZero K] {c : ℝ}

private theorem separated (u v : ZMod K) (h : |(u.val : ℝ) - v.val| < 1) : u = v := by
  have : -1 < (u.val : ℤ) - v.val ∧ (u.val : ℤ) - v.val < 1 := by
    exact_mod_cast abs_lt.mp h
  exact ZMod.val_injective K (by omega)

theorem digit_ticket {Ω : Type} (hD : 1 ≤ D) (u v : Ω → ZMod K)
    (hc : D⁻¹ ≤ |c|) (offset : ℤ → ℤ → ℝ)
    (h : ∀ x, ∃ i j : ℤ, |(i : ℝ)| ≤ D + 6 ∧ |(j : ℝ)| ≤ D + 6 ∧
      |(u x).val - c * (v x).val - offset i j| ≤ D + 2) :
    ∃ tag : Ω → Ticket D, ∀ x y, tag x = tag y → (u x = u y ↔ v x = v y) := by
  obtain ⟨tag, ht⟩ := ticket hD _ offset h
  refine ⟨tag, fun x y he => ?_⟩
  have ht := ht x y he
  constructor
  · intro hu
    rw [hu, sub_sub_sub_cancel_left, ← mul_sub, abs_mul] at ht
    symm
    apply separated
    by_contra! hh
    exact ht.not_ge (hc.trans (le_mul_of_one_le_right (abs_nonneg c) hh))
  · intro hv
    rw [hv, sub_sub_sub_cancel_right] at ht
    exact separated _ _ (ht.trans_le (inv_le_one_of_one_le₀ hD))

