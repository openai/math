module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSConst
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Mixer contracts L1
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}
variable [Coherent R] [NeutralTensor R] {M : Mixer p} (m : M.Good)
    {X : Reg R} (F G : ι → BS X)

namespace Mixer.Good
include m

lemma d₁ :
    (M.put F).d₁ (M.put G) ≤ ∑ i, (p i).weight * (F i).d₁ (G i) := by
  have u : M.put F ⊔ M.put G ≤ M.put (fun i => F i ⊔ G i) :=
    sup_le (m.mono fun i => (show F i ≤ F i ⊔ G i from le_sup_left))
      (m.mono fun i => (show G i ≤ F i ⊔ G i from le_sup_right))
  have v : M.put (fun i => F i ⊓ G i) ≤ M.put F ⊓ M.put G :=
    le_inf (m.mono fun i => (show F i ⊓ G i ≤ F i from inf_le_left))
      (m.mono fun i => (show F i ⊓ G i ≤ G i from inf_le_right))
  simp only [BS.d₁_eq, rdist_eq, mul_sub, Finset.sum_sub_distrib]
  refine (sub_le_sub (rk_mono u) (rk_mono v)).trans ?_
  exact (congrArg₂ (· - ·) (m.mean _) (m.mean _)).le

private lemma put_cash (X : Reg R) (r : ℝ) :
    M.put (fun _ => (BS.cash r : BS X)) = BS.cash r := by
  apply m.fixed
  rw [← BS.zero_addConst]
  exact BS.free_zero.addConst _

lemma weight : (∑ i, (p i).weight) = 1 := by
  have k := m.mean (fun _ => (BS.cash 1 : BS (1 : Reg R)))
  simpa only [m.put_cash, BS.mean_cash, mul_one] using k.symm

lemma d₁_le {F G : ι → BS X} {r : ℝ} (h : ∀ i, (F i).d₁ (G i) ≤ r) :
    (M.put F).d₁ (M.put G) ≤ r := by
  calc
    _ ≤ ∑ i, (p i).weight * (F i).d₁ (G i) := m.d₁ F G
    _ ≤ ∑ i, (p i).weight * r :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p i).weight_pos.le
    _ = r := by rw [← Finset.sum_mul, m.weight, one_mul]

lemma range {F : ι → BS X} {a b : ℝ} (h : ∀ i, (F i).s.InRange a b) :
    (M.put F).s.InRange a b := by
  rw [BS.range_iff, ← m.put_cash X a, ← m.put_cash X b]
  exact ⟨m.mono fun i => (h i).1, m.mono fun i => (h i).2⟩

end Mixer.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
