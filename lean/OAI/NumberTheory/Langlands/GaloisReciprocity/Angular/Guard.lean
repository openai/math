module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Budget

/-!
# Guard digits and edge probabilities
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

variable {n : ℕ}

/-- Margin at both ends using unsigned representatives. -/
def Guard (R : ℝ) (x : ZMod n) : Prop :=
  R ≤ x.val ∧ x.val + R < n

variable {R : ℝ} [NeZero n]

lemma val_int_eq {x : ZMod n} {a : ℤ} (hx : x = a)
    (h₀ : (0 : ℝ) ≤ a) (h₁ : (a : ℝ) < n) : (x.val : ℤ) = a := by
  rw [hx]
  exact (ZMod.val_intCast ..).trans (Int.emod_eq_of_lt (by exact_mod_cast h₀)
    (by exact_mod_cast h₁))

lemma Guard.val_add {x : ZMod n} (hg : Guard R x) {u : ℤ}
    (hu : |(u : ℝ)| ≤ R) :
    ((x+u).val : ℤ) = x.val + u := by
  obtain ⟨hx, hx'⟩ := hg
  obtain ⟨hu,hu'⟩ := abs_le.mp hu
  exact val_int_eq (by simp) (by push_cast; linarith) (by push_cast; linarith)

lemma usual_guard (hR : 0 ≤ R) :
    Usual (2 * ((R+1) / n)) (Guard R : ZMod n → Prop) := by
  have aux (v : ZMod n → ℕ) (hv : Function.Injective v) :
      Usual ((R+1)/n) (fun x => R < v x) := by
    rw [Usual, Nat.card_zmod, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    have hc : {x | ¬ R < v x}.ncard ≤ (↑(Finset.range (⌊R⌋₊+1)) : Set ℕ).ncard := by
      refine Set.ncard_le_ncard_of_injOn v (fun x hx => ?_) hv.injOn
      exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (not_lt.mp hx)))
    rw [Set.ncard_coe_finset, Finset.card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by push_cast; gcongr; exact Nat.floor_le hR)
  have hv : Function.Injective (fun x : ZMod n => n - x.val) := by
    intro x y h
    dsimp only at h
    apply ZMod.val_injective n
    have := x.val_lt
    have := y.val_lt
    omega
  rw [two_mul]
  refine ((aux _ (ZMod.val_injective n)).and (aux _ hv)).imp ?_
  rintro x ⟨hx, hx'⟩
  rw [Nat.cast_sub x.val_lt.le] at hx'
  exact ⟨hx.le, by linarith⟩

variable {L : ℝ} [Tall L] {i : ℤ}

lemma usual_guard_rel (hr : 1 ≤ R) (h : R ≤ n * cost L i) :
    Usual (cost L (1+i)) (Guard R : ZMod n → Prop) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  apply (usual_guard (zero_le_one.trans hr)).mono
  rw [cost_add, ← mul_div_assoc, div_le_iff₀ hn, mul_assoc, mul_comm (cost L i)]
  exact le_trans (by linarith) (mul_le_mul (tall_cost L) h (zero_le_one.trans hr) (cost_pos ..).le)

lemma usual_guard_cost {j : ℤ} (hi : 0 ≤ i) (h : cost L j ≤ n) :
    Usual (cost L (1+(i-j))) (Guard (cost L i) : ZMod n → Prop) := by
  refine usual_guard_rel ((cost_zero _).ge.trans (cost_le hi)) ?_
  exact le_trans (by rw [← cost_add, add_sub_cancel])
    (mul_le_mul_of_nonneg_right h (cost_pos ..).le)

lemma exists_mesh_size (L : ℝ) [Tall L] (i : ℤ) (hi : 0 ≤ i) :
    ∃ m : ℕ, 0 < m ∧ cost L i ≤ m ∧ (m : ℝ) ≤ cost L (i+1) := by
  have hp := cost_pos L i
  refine ⟨⌈cost L i⌉₊, Nat.ceil_pos.mpr hp, Nat.le_ceil _, (Nat.ceil_lt_add_one hp.le).le.trans ?_⟩
  exact (add_le_add le_rfl ((cost_zero L).ge.trans (cost_le hi))).trans
    (by simpa using add_cost_le L i i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
