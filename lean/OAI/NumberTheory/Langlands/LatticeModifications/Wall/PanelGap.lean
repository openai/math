module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PricePath
import Mathlib.Tactic.Ring

/-!
# Panel gaps

Sharp individual margin afforded at a destination corner. For auxiliary
panels this is just its width; for legs it is the gap to the next leg
(periodic).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {n : ℕ} {α : Type*}

def legGap (p : ℕ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1 < n then w ⟨_, h⟩ - w i
  else p * w ⟨0, by have := i.isLt; omega⟩ - w i

def panelGap (p : ℕ) (w : Fin n ⊕ α → ℝ) : Fin n ⊕ α → ℝ
  | .inl i => legGap p (w ∘ Sum.inl) i
  | .inr a => w (.inr a)

variable {p : ℕ}

lemma legGap_lower {w : Fin n → ℝ} (i : Fin n) {δ : ℝ}
    (h : ∀ j, i < j → w i + δ ≤ w j)
    (hp : ∀ j, w i + δ ≤ p * w j) :
    δ ≤ legGap p w i := by
  rw [legGap]
  split
  · rw [le_sub_iff_add_le']
    exact h _ (Nat.lt_succ_self _)
  · rw [le_sub_iff_add_le']; exact hp _

lemma InBand.panelGap_pos {w : Fin n ⊕ α → ℝ} (h : InBand p w) :
    ∀ j, 0 < panelGap p w j := by
  rintro (i|a)
  · rw [panelGap, legGap]
    split
    · exact sub_pos.mpr (h.mono (Nat.lt_succ_self _))
    · exact sub_pos.mpr (h.ratio ..)
  · exact h.pos _

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

lemma sum_legGap (w : Fin n → ℝ) (y : Fin (n+1) → A)
    (hy : y 0 = (p:ℝ) • y (Fin.last n)) :
    ∑ i, legGap p w i • y i.succ =
      ∑ i, (-w i) • (y i.succ - y i.castSucc) := by
  cases n with
  | zero => simp
  | succ n =>
    let next (i : Fin (n+1)) := legGap p w i + w i
    have e : ∑ i, next i • y i.succ = ∑ i, w i • y i.castSucc := by
      have e1 (i : Fin n) : next i.castSucc = w i.succ := by
        unfold next
        rw [legGap, dite_eq_left (by exact Nat.succ_lt_succ i.isLt), sub_add_cancel]
        rfl
      have e2 : next (Fin.last n) = p * w 0 := by
        unfold next
        rw [legGap, dite_eq_right (by simp), sub_add_cancel]
        rfl
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => w i • y i.castSucc)]
      simp_rw [e1, e2]
      rw [Fin.castSucc_zero, hy, ← mul_smul, mul_comm (w 0), add_comm]
      rfl
    simp only [next, add_smul, Finset.sum_add_distrib] at e
    simp_rw [neg_smul, smul_sub, neg_sub, Finset.sum_sub_distrib, ← e, add_sub_cancel_right]

lemma legGap_price [Module ℚ A] (hp : 1 < p) (x : Fin n → A) (w : Fin n → ℝ) :
    ∑ i, legGap p w i • pricePath p x i.succ = ∑ i, (-w i) • x i := by
  rw [sum_legGap _ _ (by rw [pricePath_cycle _ _ hp, Nat.cast_smul_eq_nsmul])]
  simp_rw [pricePath_succ, add_sub_cancel_left]


@[fun_prop] lemma continuous_panelGap (j : Fin n ⊕ α) :
    Continuous (fun w => panelGap p w j) := by
  rcases j with i|a
  · by_cases h : i.val+1 < n
    · simp only [panelGap, legGap, dite_eq_left h, Function.comp_apply]
      fun_prop
    · simp only [panelGap, legGap, dite_eq_right h, Function.comp_apply]
      fun_prop
  · exact continuous_apply _

lemma panelGap_smul (w : Fin n ⊕ α → ℝ) (r : ℝ) (j) :
    panelGap p (r • w) j = r * panelGap p w j := by
  rcases j with i|a
  · simp only [panelGap, legGap, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    split <;> ring
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
