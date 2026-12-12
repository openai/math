module

public import OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.PoleFiltration
public import Mathlib.RingTheory.Derivation.Basic

/-!
# A filtered derivation preserves regularity

Suppose a derivation takes functions with poles bounded by nO to functions
with poles bounded by (n+1)O for all n. We show it preserves all local rings.
The argument uses RR to clear denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

open Finsupp (single)

variable {O P : Place F} {f : F}

private lemma bound_at {n : ℕ} (h : Below O n f) (P : Place F) :
    -single O (n:ℤ) P ≤ P.ord f := by
  by_cases e : P = O
  · simpa [e] using h.bound
  · rw [Finsupp.single_eq_of_ne e, neg_zero]
    exact h.reg e

private lemma le_one_single (O P : Place F) : single O (1:ℤ) P ≤ 1 := by
  classical
  rw [Finsupp.single_apply]
  split <;> decide

variable [RiemannRochBounds] [IsCurve F]

private lemma denominator (O : Place F) (pos : 0 < P.ord f) :
    ∃ (n : ℕ) (g : F), Below O (n+1) g ∧ Below O n (g*f) ∧
      g ≠ 0 ∧ P.ord g = -single O (↑(n+1 : ℕ) : ℤ) P := by
  -- Impose both bounds by subtracting a fixed effective divisor B.
  let B := (single O 1 - divs f) ⊔ 0
  have b : B P = 0 := by
    dsimp only [B]
    rw [Finsupp.sup_apply, Finsupp.sub_apply, divs_apply, Finsupp.zero_apply]
    exact sup_eq_right.mpr (by have := le_one_single O P; omega)
  obtain ⟨m, hm⟩ := section_high F
  let n := (m + deg B).toNat
  obtain ⟨g, mem, ne, ord⟩ := hm (single O (↑(n+1 : ℕ) : ℤ) - B)
    (by rw [map_sub, deg_single]; omega) P
  rw [Finsupp.sub_apply, b, sub_zero] at ord
  refine ⟨n, g, below_iff.mpr ?_, below_iff.mpr ?_, ne, ord⟩
  · exact space_mono (sub_le_self _ le_sup_right) mem
  · rw [← mem_space_divs_add (P.ne_zero_of_ord_ne pos.ne')]
    refine space_mono ?_ mem
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add]
    calc
      _ ≤ _ - (single O 1 - divs f) := sub_le_sub_left le_sup_left _
      _ = divs f + single O (n:ℤ) := by abel

variable {δ : Derivation K F F}

private lemma regular_of_pos
    (h : ∀ {n f}, Below O n f → Below O (n+1) (δ f))
    (pos : 0 < P.ord f) : P.Reg (δ f) := by
  obtain ⟨n, g, below, prod, ne, ord⟩ := denominator O pos
  have id : δ f = δ (g*f) / g - (f * δ g) / g := by
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, ← sub_div, add_sub_cancel_right,
      mul_div_cancel_left₀ _ ne]
  rw [id]
  apply P.reg_sub
  · by_cases z : δ (g*f) = 0
    · simp [z]
    rw [P.reg_div_iff z ne, ord]
    exact bound_at (h prod) P
  · by_cases z : δ g = 0
    · simp [z]
    have f0 := P.ne_zero_of_ord_ne pos.ne'
    rw [P.reg_div_iff (mul_ne_zero f0 z) ne, ord, P.ord_mul f0 z]
    have low := bound_at (h below) P
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, Finsupp.add_apply] at low
    have := le_one_single O P
    omega

public lemma regular_of_filtered
    (h : ∀ {n f}, Below O n f → Below O (n+1) (δ f))
    (hf : P.Reg f) : P.Reg (δ f) := by
  rw [← sub_zero (δ f), ← δ.map_algebraMap (P.res f), ← map_sub]
  rcases P.van_sub_res hf with z | pos
  · rw [z, map_zero]; exact P.reg_zero
  · exact regular_of_pos h pos

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
