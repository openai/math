module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last
import Mathlib.Tactic.GCongr

/-! # Trial size -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open Recording Obstruction Filter

private lemma big (A B : ℕ) (ha : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ bits n ∧ B ≤ (A * bits n)^2 ∧
      (8 * (A * bits n)^2 + 1) * 512 ≤ n := by
  let C := B + 100*A
  filter_upwards [eventually_ge_atTop ((C*C)*(C*C))] with n hn
  have k : C ≤ bits n := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)
  let x := bits n
  have hx : 1 ≤ x := by unfold x; omega
  have h : 1 ≤ A*x := one_le_mul_of_one_le_of_one_le ha hx
  refine ⟨hx, ?_, ?_⟩
  · calc
      B ≤ x := by unfold x; omega
      _ ≤ A*x := Nat.le_mul_of_pos_left _ ha
      _ ≤ _ := Nat.le_self_pow (by decide : 2 ≠ 0) _
  · calc
      _ ≤ (100*A*x)^2 := by
        change (8*(A*x)^2+1)*512 ≤ _
        nlinarith only [one_le_pow₀ h (n := 2)]
      _ ≤ (x*x)^2 := by gcongr; unfold x; omega
      _ ≤ (n.sqrt)^2 := by gcongr; exact Nat.sqrt_le _
      _ ≤ n := by rw [sq]; exact Nat.sqrt_le _

private lemma row_eq (b : ℕ) : rows b = 2^(8*b+1) := by
  unfold rows Places
  rw [Fintype.card_sum, Fintype.card_fin]
  simp [half, pow_succ]; ring

private lemma tilt {b n : ℕ} (h : (8*b+1)*512 ≤ n) (j : ℕ) :
    0 < δcube n j ∧ δcube n j * (1 + Real.log (j+1 : ℝ)) * rows b ^ 512 ≤ 1 := by
  have L := Real.log_nonneg (show 1 ≤ (j+1 : ℝ) by simp)
  unfold δcube
  refine ⟨by positivity, ?_⟩
  rw [← div_div, div_mul_cancel₀ _ (by positivity), row_eq, ← pow_mul,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  simpa only [one_mul] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

/-- With aperture bounded above, take b large for repeat and bit budgets,
but not too large for cube sensitivity. -/
lemma size (b₀ : ℕ) (M : ℝ) {D H w : ℝ} (hd : 64 ≤ D) (hh : 0 ≤ H) (hw : 0 < w) :
    ∀ᶠ n in atTop, ∀ l : ℝ, D ≤ l → l ≤ M → ∀ j : ℕ,
      ∃ q : Params, ∃ b ≥ b₀, q.Valid ∧ q.Tiny j ∧
        q.R = rows b ∧ q.δ = δcube n j ∧ q.K = l^2 ∧ q.H = D ∧ q.S = 4*l ∧
        0 ≤ toll b H q.K ∧ (bits n + 1 : ℝ) * toll b H q.K ≤ w := by
  obtain ⟨A,hA⟩ := exists_nat_gt (4*M^2*H/w)
  obtain ⟨B,hB⟩ := exists_nat_gt (max (max (M^2) (4*M)) (D^32*M))
  have ha : 0 < (A : ℝ) := lt_of_le_of_lt (by positivity) hA
  filter_upwards [big A (max B b₀) (by exact_mod_cast ha)] with n hn
  intro l hl hm j
  have hd' : 1 ≤ D := by linarith only [hd]
  have hl' := hd'.trans hl
  have : 0 ≤ l := zero_le_one.trans hl'
  have hx : (1:ℝ) ≤ bits n := by exact_mod_cast hn.1
  have : 0 < (bits n : ℝ) := one_pos.trans_le hx
  let b := (A * bits n)^2
  obtain ⟨hB',hb⟩ := max_le_iff.mp hn.2.1

  have hr : (B:ℝ) ≤ rows b := by
    rw [row_eq]
    exact_mod_cast hB'.trans (le_trans (by omega) Nat.lt_two_pow_self.le)
  obtain ⟨⟨m1,m2⟩,m3⟩ := (max_le_iff.trans (and_congr_left (fun _ => max_le_iff))).mp
    (hB.le.trans hr)
  obtain ⟨pos,t⟩ := tilt hn.2.2 j
  refine ⟨⟨D,4*l,l^2,rows b,δcube n j⟩,b,hb,?_,t,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · refine ⟨?_,?_,one_le_pow₀ hl',?_,?_,?_,pos⟩ <;> dsimp
    · linarith only [hd]
    · linarith only [hd,hl]
    · exact le_trans (by gcongr) m1
    · exact le_trans (by gcongr) m2
    · rw [Real.sqrt_sq (by positivity)]
      exact le_trans (by gcongr) m3
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hh)
      (Real.sqrt_nonneg _)
  · dsimp [toll,b]
    push_cast
    rw [Real.sqrt_sq (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (2 * bits n : ℝ) * (2 * M^2 * H) := by gcongr; linarith only [hx]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp hA.le)
          (Nat.cast_nonneg (α := ℝ) (bits n))]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
