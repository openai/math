module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Flow

/-!
# Positive exact-vector solution, universal cancellation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open Hasse Hasse.Sig Finset

variable {b n q : ℕ} {s : Sig b n}

structure Loads (s : Sig b n) (q : ℕ) where
  v : s.State → ℕ
  pos : ∀ i, 0 < v i
  mass : (∑ i, v i) = 2 * denom q n
  cancels (a : s.State → ℚ) : a ⊤ = 0 → a ⊥ = 0 → ∑ i, v i • debt q a i = 0

lemma loads (h : s.Stable) (hq : 1 < q) (hc : 2*b < q) (hn : 0 < n) :
    Nonempty (Loads s q) := by
  obtain ⟨w⟩ := weights s hc
  choose v pos val using flow w h hq hc hn
  refine ⟨⟨v, pos, ?_, ?_⟩⟩
  · apply Nat.eq_of_mul_eq_mul_left w.N_pos
    rw [mul_sum]
    simp_rw [val]
    rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (flipEnds s)]
    change _ * (w.N + w.N) = _
    ring
  · intro a top bot
    have ends : debt q a ⊤ = debt q a ⊥ := by
      rw [← sub_eq_zero, debt_ends h, top, bot]
      simp
    have flip (i) : debt q a (flipEnds s i) = debt q a i := by
      by_cases hi : i = ⊤
      · rw [hi, Equiv.swap_apply_left, ends]
      by_cases hj : i = ⊥
      · rw [hj, Equiv.swap_apply_right, ends]
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    have zero : ∑ i, w.w i • debt q a i = 0 := by
      simp_rw [debt, nsmul_eq_mul]
      exact w.cancel a top
    have zero' := (Equiv.sum_comp (flipEnds s) (fun i => w.w i • debt q a i)).trans zero
    simp_rw [flip] at zero'
    apply mul_left_cancel₀ (show (w.N:ℚ) ≠ 0 by exact_mod_cast w.N_pos.ne')
    rw [mul_zero, ← nsmul_eq_mul, smul_sum]
    simp_rw [← mul_smul, val, mul_smul, add_smul]
    rw [← smul_sum, sum_add_distrib, zero, zero', add_zero, smul_zero]

private lemma pass {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (w : Loads s q) (a : s.State → A) (g : A →+ B) :
    g (∑ i, w.v i • debt q a i) = ∑ i, w.v i • debt q (g ∘ a) i := by
  simp [debt]

lemma Loads.cancel {A : Type*} [AddCommGroup A] (w : Loads s q)
    (a : s.State → A) (top : a ⊤ = 0) (bot : a ⊥ = 0) :
    ∑ i, w.v i • debt q a i = 0 := by
  classical
  let x (i : s.State) : s.State → ℤ := if a i = 0 then 0 else Pi.single i 1
  have zero : ∑ i, w.v i • debt q x i = 0 := by
    funext i
    let g : (s.State → ℤ) →+ ℚ :=
      { toFun := fun z => (z i : ℚ), map_add' := by simp, map_zero' := by simp }
    apply (Int.cast_injective (α := ℚ))
    change g _ = g 0
    rw [pass, map_zero]
    exact w.cancels _ (by simp [x, top]) (by simp [x, bot])
  let f : (s.State → ℤ) →+ A :=
    { toFun := fun z => ∑ i, z i • a i
      map_add' := by simp [add_smul, sum_add_distrib]
      map_zero' := by simp }
  have fa : f ∘ x = a := by
    funext i
    by_cases hi : a i = 0
    · simp [x, hi]
    · simp [x, hi, f, Pi.single_apply]
  rw [← fa, ← pass, zero, map_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
