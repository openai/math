module
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Elementary bookkeeping for weighted diagonal systems
-/

@[expose] public section
noncomputable section
namespace SAV.AV

variable [NNData] (X : AV)

/-- Natural exponent multiplier for this variable, complementary to its weight. -/
def factor (i : Fin X.g) : ℕ := if i.val + 1 = X.g then X.e else 1

theorem factor_pos (i : Fin X.g) : 0 < X.factor i := by
  unfold factor; split; exact X.e_pos; exact Nat.one_pos

theorem factor_le (i : Fin X.g) : X.factor i ≤ X.e := by
  unfold factor; split; exact le_rfl; exact X.e_pos

theorem factor_mul_wt (i : Fin X.g) : X.factor i * X.wt i = X.e := by
  unfold factor wt; split <;> simp

theorem factor_prod (hg : 0 < X.g) : ∏ i, X.factor i = X.e := by
  let j : Fin X.g := ⟨X.g-1, by omega⟩
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · exact if_pos (by dsimp [j]; omega)
  · intro i _ h
    exact if_neg fun he => h (Fin.ext (by dsimp [j]; omega))

end SAV.AV

namespace SAV.Inner

open OAI.NumberTheory.ShaFiniteness MvPowerSeries OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
variable {ι : Type*}

/-- Prescribed binomial jet for the equation in variable `i`. -/
def binomial (i : ι) (n : ℕ) (c : ℂ) : MvPowerSeries ι ℂ := X i ^ n - C c

lemma coeff_binomial_int (w : World) [Mist.Ultra w.v] {c : ℂ} (hc : w.v c ≤ 1)
    (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    w.v (coeff α (binomial i n c)) ≤ 1 := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  split_ifs <;> mist only [hc]

lemma coeff_binomial_mem {K : Amb} {c : ℂ} (hc : c ∈ K) (i : ι) (n : ℕ) (α : ι →₀ ℕ) :
    coeff α (binomial i n c) ∈ K := by
  classical
  rw [binomial, map_sub, coeff_X_pow, coeff_C]
  apply K.sub_mem <;> split <;> simp [hc]

end SAV.Inner
