module
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open Matrix
variable (K : Type) [Field K] (n : ℕ)

/-- Truncated shift. -/
def switch (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val = j.val + k then 1 else 0

theorem switch_mul [Fintype (Fin n)] (k l : ℕ) :
    switch K n k * switch K n l = switch K n (l+k) := by
  ext i j
  simp only [mul_apply, switch, of_apply]
  split
  next e =>
    let a : Fin n := ⟨j.val + l, by omega⟩
    rw [Finset.sum_eq_single a]
    · simp [e,a,Nat.add_assoc]
    · intro b _ h
      have : b.val ≠ j.val + l := fun q => h (Fin.ext q)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    split_ifs <;> simp; omega

theorem switch_pow [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ) :
    (switch K n 1)^k = switch K n k := by
  induction k with
  | zero =>
    ext; simp [switch,one_apply,Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ',ih,switch_mul]

theorem switch_vanish :
    switch K n n = 0 := by
  ext; simp [switch]; omega

theorem switch_reverse [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ) (i j : Fin n) (h : j.val + k < n) :
    ((switch K n k)ᵀ * switch K n k) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  simp only [mul_apply,switch,transpose_apply,of_apply]
  rw [Finset.sum_eq_single ⟨_,h⟩]
  · simp [one_apply,Fin.ext_iff,eq_comm]
  · intro a _ e
    simp [show a.val ≠ j.val+k from fun q => e (Fin.ext q)]
  · simp

variable [NumberField K]

private theorem guarded (A : Matrix (Fin n) (Fin n) K)
    (p : Fin n → Fin n → Prop)
    (u : ∀ i j l, p i j → p i l → j = l)
    (r : ∀ i j, A i j = if p i j then 1 else 0) :
    Integral A ∧ rowHt A ≤ 0 := by
  constructor
  · intro i j
    rw [r]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  refine rowHt_le.mpr ⟨le_rfl,fun σ i => ?_⟩
  simp only [Real.exp_zero]
  by_cases h : ∃ j, p i j
  · obtain ⟨j,h⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [r,h]
    · intro l _ e
      simp [r,show ¬p i l from fun g => e (u i l j g h)]
    · simp
  · push Not at h; simp [r,h]

theorem switch_ok (k : ℕ) : Integral (switch K n k) ∧ rowHt (switch K n k) ≤ 0 :=
  guarded K n _ (fun i j => i.val = j.val+k) (by intros; omega) (by intros; simp [switch])

theorem reverse_ok (k : ℕ) : Integral (switch K n k)ᵀ ∧ rowHt (switch K n k)ᵀ ≤ 0 :=
  guarded K n _ (fun i j => j.val = i.val+k) (by intros; omega) (by intros; simp [switch])

end OAI.NumberTheory.RankCircuits.Square.Uke
