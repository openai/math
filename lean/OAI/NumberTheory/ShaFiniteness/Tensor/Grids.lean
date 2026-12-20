module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import OAI.NumberTheory.ShaFiniteness.Scale
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Tensor.Grids
open Filter Topology

def count (n : ℕ) : ℕ := (n+1) * n.factorial
def point (n i : ℕ) : ℚ := -(n:ℚ) - i / (n.factorial : ℚ)

lemma pos (n) : 0 < (count n : ℝ) := by
  have := n.factorial_pos
  unfold count
  positivity

def avg (n : ℕ) : (ℚ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ Finset.range (count n), f (point n i)) / count n
  map_add' := by intros; simp [Finset.sum_add_distrib, add_div]
  map_smul' := by intros; simp [← Finset.mul_sum, mul_div_assoc]

lemma avg_apply (n) (f) : avg n f =
    (∑ i ∈ Finset.range (count n), f (point n i)) / count n := rfl

lemma const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  simp [avg_apply, (pos n).ne']

lemma mono (n) : Monotone (avg n) := by
  intro f g h
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (pos n).le

lemma fee {B : Type*} {bill : ℚ → (B → ℝ) → ℝ} (hf : ∀ q, IsFee (bill q))
    (n) : IsFee (fun b => avg n (bill · b)) :=
  (IsFee.sum (fun _ _ => hf _)).div_const (pos n).le

private lemma boundary {f : ℕ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) (n k : ℕ) :
    |(∑ i ∈ Finset.range n, f (k+i)) - ∑ i ∈ Finset.range n, f i| ≤ k * (2*C) := by
  have e := (Finset.sum_range_add f k n).symm
  rw [add_comm k n, Finset.sum_range_add] at e
  have bound (g : ℕ → ℕ) : |∑ i ∈ Finset.range k, f (g i)| ≤ k * C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i _ => hf _)).trans ?_)
    simp
  obtain ⟨h1,h2⟩ := abs_le.mp (bound (n + ·))
  obtain ⟨h3,h4⟩ := abs_le.mp (bound (fun i => i))
  rw [abs_le]
  constructor <;> linarith

private lemma match_index {p : ℚ} (hp : 0 ≤ p) {n : ℕ} (hn : p.den ≤ n) :
    ∃ k : ℕ, (k : ℚ) = p * n.factorial := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial p.den_pos hn
  refine ⟨p.num.toNat * m, ?_⟩
  have he : (p.num.toNat : ℚ) = p.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)
  rw [hm, Nat.cast_mul, Nat.cast_mul, he, ← p.den_mul_eq_num]
  ring

private lemma tendsto_sub_nonneg {p : ℚ} (hp : 0 ≤ p)
    {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q - p)) - avg n f) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => p * (2*C) / ((n:ℝ)+1)) ?_
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop p.den] with n hn
  obtain ⟨k,hk⟩ := match_index hp hn
  have := n.factorial_pos
  have step (i) : point n i - p = point n (k+i) := by
    rw [point, point, Nat.cast_add, hk]
    field_simp
    ring
  simp only [Real.norm_eq_abs, avg_apply, step, ← sub_div, abs_div, abs_of_pos (pos n)]
  refine (div_le_div_of_nonneg_right (boundary (f := f ∘ point n) (fun i => hf _) _ k)
    (pos n).le).trans ?_
  have hk' : (k:ℝ) = p * (n.factorial:ℝ) := by exact_mod_cast hk
  rw [hk', count]
  push_cast
  apply le_of_eq
  field_simp

lemma tendsto_translate (p : ℚ) {f : ℚ → ℝ} {C : ℝ} (hf : ∀ q, |f q| ≤ C) :
    Tendsto (fun n => avg n (fun q => f (q + p)) - avg n f) atTop (𝓝 0) := by
  rcases le_total p 0 with h|h
  · simpa using tendsto_sub_nonneg (neg_nonneg.mpr h) hf
  · simpa using (tendsto_sub_nonneg h (f := fun q => f (q+p)) (fun q => hf _)).neg

end Tensor.Grids
end OAI.NumberTheory.ShaFiniteness
