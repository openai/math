module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Shares
public import OAI.NumberTheory.RankCircuits.Sharp.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Encoder

namespace Token

variable {k : ℕ}

/-- Shape for bulk budgets. Slightly below linear,
leaving a square-root gap when subdividing. -/
def shape (k : ℕ) : ℝ := k - 0.5 * √(k:ℝ)

lemma shape_nonneg (k) : 0 ≤ shape k := by
  rcases Nat.eq_zero_or_pos k with h|h <;> cash [√(k:ℝ)-1] unfold [shape]

lemma Allocation.gap {s} (m : Allocation k s) (hk : 0 < k) :
    Trio.total (fun j => shape (m.n j)) + √(k:ℝ)/1000 ≤ shape k := by
  have h j : 1.003 * (m.n j : ℝ) ≤ √(m.n j : ℝ) * √(k:ℝ) := by
    have : 1.003 * √(m.n j : ℝ) ≤ √(k:ℝ) := by cash [m.shrinks j]
    cash
  have e := m.total
  dsimp only [Trio.total,shape] at *
  cash [h 0,h 1,h 2]

/-- Absolute token constant for fuel C. -/
def reserve (C : ℝ) := max (exp (10^6)) (10^40*C)

lemma reserve_big (C) : 32 ≤ reserve C := by
  cash [add_one_le_exp (10^6)] unfold [reserve]

/-- Bulk rate (multiplies shape). -/
def speed (A t : ℝ) (thin : Bool) := if thin then exp (-t) else A*t

/-- Width bonus for thin nodes: important up through moderately
large k. -/
def bonus (A t : ℝ) (thin : Bool) (k : ℕ) :=
  if thin then t + (A/100)*t * max 0 (10*t - log k) else 0

def cost (A t : ℝ) (thin : Bool) (k : ℕ) :=
  speed A t thin * shape k - bonus A t thin k

variable {A C t : ℝ}

lemma speed_nonneg (hA : 32 ≤ A) (ht : A ≤ t) (thin) : 0 ≤ speed A t thin := by
  unfold speed; split <;> cash [exp_pos (-t)]

lemma bonus_nonneg (hA : 32 ≤ A) (ht : A ≤ t) (thin k) :
    0 ≤ bonus A t thin k := by
  unfold bonus; split <;> cash

lemma cost_le (hA : 32 ≤ A) (ht : A ≤ t) (thin k) :
    cost A t thin k ≤ tokError k A t thin := by
  unfold cost tokError speed shape bonus
  split <;> cash [exp_pos (-t)]

lemma one (hA : 1000 ≤ A) (ht : A ≤ t) (thin : Bool) :
    (if thin then -A*t^2 else 100*t) + 1 ≤ cost A t thin 1 := by
  simp only [cost,speed,shape,bonus,Nat.cast_one,log_one,sqrt_one]
  split <;> cash [exp_pos (-t)]

def needed (C A t : ℝ) (thin : Bool) (k : ℕ) :=
  max 0 (bonus A t thin k + 10^29*C*precision t k -
    speed A t thin * (√(k:ℝ)/1000))

private lemma slow (hk : 1 ≤ k) : log k ≤ 4 * √(√(k:ℝ)) := by
  have h := log_le_sub_one_of_pos (show 0 < √(√(k:ℝ)) by cash)
  rw [log_sqrt (by cash), log_sqrt (by cash)] at h
  cash

/-- Bulk can pay for overhead in fat runs. -/
lemma fat (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t) (hk : 1 ≤ k) :
    needed C A t false k = 0 := by
  simp [needed,speed,bonus,precision]
  have h : t + log k ≤ 10*t*√(k:ℝ) := by cash [slow hk,reserve_big C,√(k:ℝ)-1,√(k:ℝ)-√√(k:ℝ)]
  cash [reserve_big C,C*(t*√(k:ℝ))] unfold [reserve]

/-- Bulk can pay in thin runs at large k as well. -/
lemma large_k (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t) (hk : 1 ≤ k)
    (large : 10*t ≤ log k) :
    10^29*C*precision t k ≤ exp (-t)*(√(k:ℝ)/1000) := by
  have ht' := ((reserve_big C).trans hA).trans ht
  have h : precision t k ≤ 1000 * √(√(k:ℝ)) := by cash [slow hk] unfold [precision]
  have high : 10^40 * C ≤ exp t := by cash [add_one_le_exp t] unfold [reserve]
  lcash

lemma covered (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t)
    (hk : 1 ≤ k) {j : ℕ} (hj : 1 ≤ j) (shrinks : j ≤ 0.99 * (k:ℝ)) (thin) :
    needed C A t thin k ≤ bonus A t thin j := by
  have ha := (reserve_big C).trans hA
  have b := bonus_nonneg ha ht thin j
  cases thin
  · rwa [fat hC hA ht hk]
  refine max_le b ?_
  by_cases large : 10*t ≤ log k
  · have paid := large_k hC hA ht hk large
    simp only [bonus,speed, ↓reduceIte]
    cash
  have e : log j ≤ log k - 0.01 := by
    have l := log_le_sub_one_of_pos (show 0 < (j:ℝ)/k by cash)
    rw [log_div (by cash) (by cash)] at l
    cash
  have paid : 10^29*C*precision t k ≤ (A/100)*t*0.01 := by
    cash unfold [reserve,precision]
  simp only [bonus,speed, ↓reduceIte]
  cash [exp_pos (-t)]

/-- Spend rule: from three children, budget for the parent. The
contribution requirements are only for nonzero children. -/
lemma pay (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t)
    (hk : 1 ≤ k) {s} (m : Allocation k s) (thin) :
    ∃ a : Trio ℝ, ∃ b : ℝ,
      (∀ j, 0 ≤ a j) ∧ 0 ≤ b ∧
      (∀ j, 0 < m.n j → cost A t thin (m.n j) ≤ a j - b) ∧
      a.total - b + 10^29*C*precision t k ≤ cost A t thin k := by
  have v := speed_nonneg ((reserve_big C).trans hA) ht thin
  refine ⟨fun j => speed A t thin * shape (m.n j), needed C A t thin k,
    fun _ => mul_nonneg v (shape_nonneg _), le_max_left .., ?_, ?_⟩
  · intro j hj
    exact sub_le_sub_left (covered hC hA ht hk hj (m.shrinks j) thin) _
  dsimp only [Trio.total]
  cash [m.gap hk] unfold [Trio.total,cost,needed]

lemma Center.leaf {a} (h : Center 1 a) (hA : reserve C ≤ A) :
    1/A ≤ exp a ∧ exp a ≤ A := by
  have : exp (10^6) ≤ A := (le_max_left ..).trans hA
  constructor <;> lcash unfold [Center]

lemma reserve1000 (C) : 1000 ≤ reserve C := by
  cash [add_one_le_exp (10^6)] unfold [reserve]

end Token
end OAI.NumberTheory.RankCircuits.Sharp
