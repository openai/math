module

public import OAI.NumberTheory.Langlands.NeutralSeed
import OAI.NumberTheory.Langlands.NFlag.Cross

/-!
# Re-weighting and rounding scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Finset

variable {n m : ℕ} {v : ℕ → ℕ}

def idx (n : ℕ) (v : ℕ → ℕ) (k : ℕ) :=
  Nat.find (show ∃ i, n < i ∨ k ≤ v i from ⟨n+1, Or.inl (by omega)⟩)

theorem idx_spec (n : ℕ) (v : ℕ → ℕ) (k) :
    n < idx n v k ∨ k ≤ v (idx n v k) := Nat.find_spec (p := fun i => n < i ∨ k ≤ v i) _

theorem idx_min {k i} (h : n < i ∨ k ≤ v i) :
    idx n v k ≤ i := Nat.find_min' _ h

theorem idx_mono : Monotone (idx n v) :=
  fun _ j h => idx_min ((idx_spec n v j).imp_right h.trans)

theorem idx_le_iff (hv : Monotone v) {k i} (hi : i ≤ n) : idx n v k ≤ i ↔ k ≤ v i :=
  ⟨fun h => ((idx_spec n v k).resolve_left ((h.trans hi).not_gt)).trans (hv h),
    fun h => idx_min (.inr h)⟩

variable {L : Type*} [Lattice L] [BoundedOrder L] (F G : NFlag n L)

/-- Change scores by v. -/
def reweight (hv : Monotone v) (vm : v n ≤ m) : NFlag m L where
  ge i := F.ge (idx n v i)
  anti := F.anti.comp_monotone idx_mono
  at_zero := by
    rw [show idx n v 0 = 0 from Nat.eq_zero_of_le_zero (idx_min (.inr (by omega))), at_zero]
  at_end := by
    apply F.ge_eq_bot
    rw [← not_le, idx_le_iff hv le_rfl]
    omega

section

variable [Ranked L] (hv : Monotone v) (vm : v n ≤ m)

theorem cell_reweight (a b) :
    (F.reweight hv vm).cell (G.reweight hv vm) a b =
      F.eval G (fun i j => if v i = a ∧ v j = b then 1 else 0) := by
  rw [cell]
  dsimp only [reweight]
  rw [← eval_rect _ _ (idx_mono (Nat.le_succ a)) (idx_mono (Nat.le_succ b))]
  refine eval_congr _ _ (fun i hi j hj _ => ?_)
  simp only [← not_le, idx_le_iff hv hi, idx_le_iff hv hj]
  split_ifs <;> try rfl
  all_goals omega

theorem eval_reweight (f) :
    (F.reweight hv vm).eval (G.reweight hv vm) f =
      F.eval G (fun i j => f (v i) (v j)) := by
  rw [eval]
  simp_rw [cell_reweight, mul_comm _ (f _ _), ← eval_mul, ← eval_sum]
  refine eval_congr _ _ (fun i hi j hj _ => ?_)
  have his : v i ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le ((hv hi).trans vm))
  have hjs : v j ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le ((hv hj).trans vm))
  simp only [ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, his, hjs, ↓reduceIte]

end

open Real

variable {w : ℕ → ℝ} {R : ℝ}

private theorem sq_round {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    (x - y)^2 ≤ 2 * ((⌊x+R⌋₊ : ℝ) - ⌊y+R⌋₊)^2 + 2 := by
  let a := (⌊x+R⌋₊ : ℝ)
  let b := (⌊y+R⌋₊ : ℝ)
  have a1 : a ≤ x+R := Nat.floor_le (by linarith [(abs_le.mp hx).1])
  have a2 : x+R < a+1 := Nat.lt_floor_add_one _
  have b1 : b ≤ y+R := Nat.floor_le (by linarith [(abs_le.mp hy).1])
  have b2 : y+R < b+1 := Nat.lt_floor_add_one _
  have h : (x-y-(a-b))^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith only [a1,a2,b1,b2]
  change _ ≤ 2 * (a-b)^2 + 2
  linarith only [h, sq_nonneg (x-y-2*(a-b))]

variable {C : Ac} [Abel C] [Measured C] {P : C} {I : Type*} [Finite I]

/-- Round after a shift by R. -/
theorem round_cuts (A : NFlag n (Sb (copies I P))) (hw : Monotone w)
    (b : ∀ i, i ≤ n → |w i| ≤ R) :
    ∃ G : NFlag ⌊2*R⌋₊ (Sb (copies I P)),
      (∀ i, G.ge i = ⊥ ∨ ∃ j ≤ n, G.ge i = A.ge j ∧ ∀ k < j, w k < w j) ∧
      (∀ f c, A.RealLoss w f c → ∀ k : ℕ, c ≤ k → Loss f G G k) ∧
      A.realSwitch w ^ 2 ≤ 2 * G.switchRms ^ 2 + 2 := by
  let z i := ⌊w i + R⌋₊
  have zmono : Monotone z := fun _ _ h => Nat.floor_mono (add_le_add (hw h) le_rfl)
  have zm : z n ≤ ⌊2*R⌋₊ := Nat.floor_mono (by linarith [(abs_le.mp (b n le_rfl)).2])
  refine ⟨A.reweight zmono zm, ?_, ?_, ?_⟩
  · intro i
    let j := idx n z i
    rcases lt_or_ge n j with h|h
    · exact .inl (A.ge_eq_bot h)
    · refine .inr ⟨j,h,rfl,?_⟩
      intro k hk
      by_contra! he
      have : z j ≤ z k := Nat.floor_mono (add_le_add he le_rfl)
      have : i ≤ z k := ((idx_le_iff zmono h).mp le_rfl).trans this
      exact hk.not_ge (idx_min (.inr this))
  · intro f c hf k hc t
    let i := idx n z (t+k)
    change f.Sends (A.ge i) (A.ge (idx n z t))
    rw [Mor.sends_iff_push]
    rcases lt_or_ge n i with hi|hi
    · simp [A.ge_eq_bot hi]
    cases he : idx n z t with
    | zero => simp
    | succ j =>
      have hj : j ≤ n := Nat.le_of_succ_le_succ (by
        change j+1 ≤ _; rw [← he]; exact idx_min (.inl (by omega)))
      rw [← Mor.sends_iff_push]
      apply hf i hi j hj
      have hiw : (t:ℝ) + k ≤ w i + R := by
        have h1 : t+k ≤ z i := (idx_le_iff zmono hi).mp le_rfl
        have h2 : (z i : ℝ) ≤ w i + R := Nat.floor_le (by linarith [(abs_le.mp (b i hi)).1])
        exact le_trans (by exact_mod_cast h1) h2
      have hjw : w j + R < t := by
        have h1 : z j < t := not_le.mp ((idx_le_iff zmono hj).not.mp (by omega))
        have h2 : w j + R < (z j : ℝ) + 1 := Nat.lt_floor_add_one _
        exact h2.trans_le (by exact_mod_cast h1)
      linarith
  · have h1 : (A.reweight zmono zm).replicate I = (A.replicate I).reweight zmono zm := by
      ext : 1; rfl
    have h2 : (A.reweight zmono zm).other = A.other.reweight zmono zm := by
      ext : 1; rfl
    rw [realSwitch,
      Real.sq_sqrt (div_nonneg (eval_nonneg _ _ (fun _ _ => sq_nonneg _)) ((len C).nonneg _)),
      switchRms_sq, switchCost, ← eval_sq_sub, h1, h2, eval_reweight]
    rcases ((len C).nonneg (copies (I × I) P)).eq_or_lt with h|h
    · rw [← h]
      norm_num
    rw [div_le_iff₀ h, add_mul, mul_assoc, div_mul_cancel₀ _ h.ne',
      mul_comm (2:ℝ) (len C _), ← mass_sb_top, ← (A.replicate I).eval_const A.other,
      ← eval_mul, ← eval_add]
    exact eval_mono_cell _ _ (fun i hi j hj _ => sq_round (b i hi) (b j hj))

theorem round_exists (A : NFlag n (Sb (copies I P))) (hw : Monotone w)
    (b : ∀ i, i ≤ n → |w i| ≤ R) :
    ∃ G : NFlag ⌊2*R⌋₊ (Sb (copies I P)),
      (∀ f c, A.RealLoss w f c → ∀ k : ℕ, c ≤ k → Loss f G G k) ∧
      A.realSwitch w ^ 2 ≤ 2 * G.switchRms ^ 2 + 2 := by
  obtain ⟨G,-,h⟩ := A.round_cuts hw b
  exact ⟨G,h⟩

end OAI.NumberTheory.Langlands.NFlag
