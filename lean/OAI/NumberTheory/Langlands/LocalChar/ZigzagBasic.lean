module

public import OAI.NumberTheory.Langlands.LocalChar.ZigzagDefs
import Mathlib.GroupTheory.Perm.Sign

/-!
# Holomorphic powers and Zigzag
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

@[simp] theorem holo_one : holo (K := K) 1 = 0 := by simp [holo]

theorem holo_mul (χ η : LocalChar K) : holo (χ * η) = holo χ + holo η := by
  unfold holo
  rw [weight_mul, param_mul]
  split
  · rfl
  · push_cast; ring

theorem holo_real (hr : absDegree K = 1) (m : ℤ) (s : ℂ) : holo (arch K m s) = s := by
  simp [holo, hr]

theorem holo_complex (hc : absDegree K = 2) (m : ℤ) (s : ℂ) :
    holo (arch K m s) = s + m / 2 := by
  simp [holo, hc, weight_arch]

section
variable (K)

theorem holPow_add (k l : ℤ) : holPow K (k+l) = holPow K k * holPow K l := by
  simp [holPow, add_div, arch_add]

@[simp] theorem holPow_zero : holPow K 0 = 1 := by
  rw [← mul_eq_left (a := holPow K 0), ← holPow_add, add_zero]

@[simp] theorem holPow_neg (k : ℤ) : holPow K (-k) = (holPow K k)⁻¹ := by
  simp [holPow, neg_div, arch_neg]

@[simp] theorem holo_holPow (k : ℤ) : holo (holPow K k) = k := by
  rcases absDegree_arch K with hr | hc
  · simp [holPow, holo_real hr, hr]
  · rw [holPow, holo_complex hc, hc]
    push_cast
    ring

end

namespace Zigzag

variable {n : ℕ} {x y : Fin n → LocalChar K}

theorem cons (h : Zigzag x y) (χ : LocalChar K) :
    Zigzag (Fin.cons χ x) (Fin.cons χ y) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | swap x i j h =>
    have e : Fin.cons χ (x ∘ Equiv.swap i j) =
        Fin.cons χ x ∘ Equiv.swap i.succ j.succ := by
      funext l
      cases l using Fin.cases with
      | zero => simp [Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
      | succ l =>
        simp only [Fin.cons_succ, Function.comp_apply]
        rw [← Function.Injective.map_swap (Fin.succ_injective _), Fin.cons_succ]
    rw [e]
    exact .swap _ i.succ j.succ (congrArg Nat.succ h)
  | cross x y i j h k hk hi hj ho =>
    refine .cross _ _ i.succ j.succ (congrArg Nat.succ h) k (by simpa) (by simpa using hi) (by simpa) ?_
    intro l
    cases l using Fin.cases with
    | zero => simp
    | succ l => simpa using ho l

theorem perm (x : Fin n → LocalChar K) (σ : Equiv.Perm (Fin n)) : Zigzag x (x ∘ σ) := by
  cases n with
  | zero =>
    rw [show x ∘ σ = x from funext (fun i => i.elim0)]
    exact .refl _
  | succ n =>
    have h : σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (n+1)))) := trivial
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ] at h
    induction h using Submonoid.closure_induction generalizing x with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact .swap _ i.castSucc i.succ rfl
    | one => exact .refl x
    | mul _ _ _ _ h h' => exact (h x).trans (h' _)

theorem cross_int (i j : Fin n) (h : i.val + 1 = j.val) (k : ℤ)
    (hk : holo (x i) + k = holo (x j))
    (hi : y i = x i * holPow K k) (hj : y j = x j * holPow K (-k))
    (ho : ∀ l, l ≠ i → l ≠ j → y l = x l) : Zigzag x y := by
  rcases lt_trichotomy k 0 with hn | rfl | hp
  · have hnat : (k.natAbs : ℤ) = -k := by omega
    refine .cross _ _ i j h ⟨k.natAbs, by omega⟩ ?_ ?_ ?_ ho
    · change _ = (k.natAbs : ℂ)
      rw [← Int.cast_natCast, hnat, Int.cast_neg, ← hk]
      ring
    · change _ = _ * holPow K (-(k.natAbs : ℤ))
      rwa [hnat, neg_neg]
    · change _ = _ * holPow K k.natAbs
      rwa [hnat]
  · have he : y = x := by
      funext l
      by_cases hi' : l = i
      · simp [hi', hi]
      by_cases hj' : l = j
      · simp [hj', hj]
      exact ho _ hi' hj'
    exact he ▸ Zigzag.refl _
  · have hnat : (k.natAbs : ℤ) = k := by omega
    apply Zigzag.symm
    refine .cross _ _ i j h ⟨k.natAbs, by omega⟩ ?_ ?_ ?_ (fun l a b => (ho l a b).symm)
    · change _ = (k.natAbs : ℂ)
      rw [← Int.cast_natCast, hnat, hi, hj, holo_mul, holo_mul, holo_holPow, holo_holPow,
        Int.cast_neg, hk]
      ring
    · change _ = _ * holPow K (-(k.natAbs : ℤ))
      rw [hnat, holPow_neg, hi, mul_inv_cancel_right]
    · change _ = _ * holPow K k.natAbs
      rw [hnat, hj, holPow_neg, inv_mul_cancel_right]

end Zigzag
end OAI.NumberTheory.Langlands.LocalChar
