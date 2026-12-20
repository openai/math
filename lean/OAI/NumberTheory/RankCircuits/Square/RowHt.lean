module
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open Real NumberField

variable {K α ι κ ρ : Type*} [Field K]

def logMax (f : α → ℝ) := log (max 1 (⨆ a, f a))
theorem logMax_nonneg (f : α → ℝ) : 0 ≤ logMax f :=
  log_nonneg (le_max_left ..)
theorem logMax_le [Finite α] {f : α → ℝ} {r : ℝ} :
    logMax f ≤ r ↔ 0 ≤ r ∧ ∀ a, f a ≤ exp r := by
  rw [logMax, log_le_iff_le_exp (by positivity), max_le_iff, one_le_exp_iff]
  rcases isEmpty_or_nonempty α with h | h
  · simp [(exp_pos r).le]
  · rw [ciSup_le_iff (Set.finite_range f).bddAbove]

/-- Log⁺ house (worst archimedean log). -/
def house (x : K) := logMax (fun σ : Arch K => ‖σ x‖)

/-- Integral entries. -/
def Integral (A : Matrix ι κ K) := ∀ i j, IsIntegral ℤ (A i j)

/-- Log⁺ max row ℓ¹ over all archimedean embeddings. -/
def rowHt (A : Matrix ι κ K) :=
  logMax fun z : Arch K × ι => ∑' j, ‖z.1 (A z.2 j)‖

theorem house_nonneg (x : K) : 0 ≤ house x := logMax_nonneg _
theorem rowHt_nonneg (A : Matrix ι κ K) : 0 ≤ rowHt A := logMax_nonneg _

section Integral

variable {A B : Matrix ι κ K}

theorem integral_zero : Integral (0 : Matrix ι κ K) :=
  fun _ _ => isIntegral_zero

theorem Integral.add (ha : Integral A) (hb : Integral B) : Integral (A+B) :=
  fun i j => (ha i j).add (hb i j)

theorem Integral.neg (ha : Integral A) : Integral (-A) :=
  fun i j => (ha i j).neg

theorem Integral.smul (ha : Integral A) {x : K} (hx : IsIntegral ℤ x) : Integral (x • A) :=
  fun i j => hx.mul (ha i j)

theorem Integral.mul [Fintype κ] {B : Matrix κ ρ K} (ha : Integral A) (hb : Integral B) :
    Integral (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsIntegral.sum _ (fun l _ => (ha i l).mul (hb l j))

theorem integral_one [DecidableEq ι] : Integral (1 : Matrix ι ι K) := by
  intro i j; rw [Matrix.one_apply]; split
  exact isIntegral_one
  exact isIntegral_zero

end Integral

variable [NumberField K]

theorem house_le {x : K} {r : ℝ} :
    house x ≤ r ↔ 0 ≤ r ∧ ∀ σ : Arch K, ‖σ x‖ ≤ exp r :=
  logMax_le

theorem le_house (σ : Arch K) (x : K) : ‖σ x‖ ≤ exp (house x) :=
  (house_le.mp le_rfl).2 σ

theorem house_zero : house (0 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_one : house (1 : K) = 0 :=
  le_antisymm (by simp [house_le]) (house_nonneg _)

theorem house_mul (x y : K) :
    house (x*y) ≤ house x + house y := by
  refine house_le.mpr ⟨add_nonneg (house_nonneg _) (house_nonneg _),fun σ => ?_⟩
  rw [map_mul, norm_mul, exp_add]
  exact mul_le_mul (le_house ..) (le_house ..) (norm_nonneg _) (exp_pos _).le

variable [Finite ι]

theorem rowHt_le [Fintype κ] {A : Matrix ι κ K} {r : ℝ} :
    rowHt A ≤ r ↔ 0 ≤ r ∧ ∀ (σ : Arch K) i, ∑ j, ‖σ (A i j)‖ ≤ exp r := by
  simp only [rowHt,logMax_le,tsum_fintype,Prod.forall]

theorem le_rowHt [Fintype κ] (A : Matrix ι κ K) (σ : Arch K) (i : ι) :
    ∑ j, ‖σ (A i j)‖ ≤ exp (rowHt A) :=
  (rowHt_le.mp le_rfl).2 σ i

theorem rowHt_mul [Fintype κ] [Finite ρ] (A : Matrix ι κ K) (B : Matrix κ ρ K) :
    rowHt (A * B) ≤ rowHt A + rowHt B := by
  cases nonempty_fintype ρ
  refine rowHt_le.mpr ⟨add_nonneg (rowHt_nonneg _) (rowHt_nonneg _),fun σ i => ?_⟩
  simp only [Matrix.mul_apply,map_sum,map_mul,exp_add]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans
  rw [Finset.sum_comm]
  simp only [norm_mul, ← Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_rowHt ..) (norm_nonneg _)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_rowHt ..) (exp_pos _).le

theorem rowHt_one [DecidableEq ι] : rowHt (1 : Matrix ι ι K) = 0 := by
  cases nonempty_fintype ι
  apply le_antisymm _ (rowHt_nonneg _)
  simp [rowHt_le,Matrix.one_apply, apply_ite]

variable [Finite κ] (A B : Matrix ι κ K)

theorem rowHt_zero : rowHt (0 : Matrix ι κ K) = 0 := by
  cases nonempty_fintype κ
  exact le_antisymm (by simp [rowHt_le]) (rowHt_nonneg _)

theorem rowHt_neg : rowHt (-A) = rowHt A := by
  cases nonempty_fintype κ
  exact eq_of_forall_ge_iff fun r => by simp [rowHt_le]

theorem rowHt_add :
    rowHt (A+B) ≤ max (rowHt A) (rowHt B) + 1 := by
  cases nonempty_fintype κ
  apply rowHt_le.mpr
  refine ⟨add_nonneg (le_max_of_le_left (rowHt_nonneg _)) zero_le_one, fun σ i => ?_⟩
  simp only [Matrix.add_apply,map_add]
  apply (Finset.sum_le_sum fun j _ => norm_add_le ..).trans
  rw [Finset.sum_add_distrib,exp_add]
  exact calc
    _ ≤ exp (rowHt A) + exp (rowHt B) := add_le_add (le_rowHt ..) (le_rowHt ..)
    _ ≤ exp (max (rowHt A) (rowHt B)) * 2 := by
      rw [mul_two]; exact add_le_add (exp_le_exp.mpr (le_max_left ..)) (exp_le_exp.mpr (le_max_right ..))
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le

theorem rowHt_smul (x : K) :
    rowHt (x • A) ≤ house x + rowHt A := by
  cases nonempty_fintype κ
  apply rowHt_le.mpr
  refine ⟨add_nonneg (house_nonneg _) (rowHt_nonneg _), fun σ i => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul,map_mul,norm_mul,← Finset.mul_sum,exp_add]
  exact mul_le_mul (le_house ..) (le_rowHt ..) (by positivity) (exp_pos _).le

end OAI.NumberTheory.RankCircuits.Square
