module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.SprayTriangle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Casting a lower triangular shear

For a packet of rows (Paper 4, `rates:coarse`), a rational brush will
act compatibly on several objects. Each time it's an honest additive
automorphism, by triangularity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates


open Matrix

variable {ρ : Type}

/-- Lower unitriangular brush, relative to row levels. -/
structure CastFlow (l : ρ → ℕ) (B : Matrix ρ ρ ℚ) : Prop where
  diag (i : ρ) : B i i = 1
  step {i j : ρ} (hne : i ≠ j) (h : B i j ≠ 0) : l j < l i

namespace CastFlow

variable {l : ρ → ℕ} {B : Matrix ρ ρ ℚ}
    [Fintype ρ] {X : ρ → Type} [∀ i, AddCommGroup (X i)]

/-- Combine entry actions `X j → X i` according to the brush. -/
def cast (h : CastFlow l B) (E : (i j : ρ) → (X j →+ X i))
    (hd : ∀ i x, B i i = 1 → E i i x = x) (hz : ∀ i j x, B i j = 0 → E i j x = 0) :
    (∀ i, X i) ≃+ (∀ i, X i) :=
  AddEquiv.ofBijective (show (∀ i, X i) →+ (∀ i, X i) from {
    toFun x i := ∑ j, E i j (x j)
    map_zero' := by funext; simp
    map_add' _ _ := by funext; simp [Finset.sum_add_distrib] })
    (Sprayer.triangular_add l _ fun i x y hxy => by
      classical
      have r (x : ∀ i, X i) : -x i + ∑ j, E i j (x j) =
          ∑ j ∈ Finset.univ.erase i, E i j (x j) := by
        nth_rw 1 [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [hd i _ (h.diag i), neg_add_cancel_left]
      change -x i + ∑ j, E i j (x j) = -y i + ∑ j, E i j (y j)
      rw [r, r]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases he : B i j = 0
      · rw [hz i j _ he, hz i j _ he]
      rw [hxy j (h.step (Finset.mem_erase.mp hj).1.symm he)])

lemma cast_apply (h : CastFlow l B) (E : (i j : ρ) → (X j →+ X i)) (hd hz) (x) (i : ρ) :
    h.cast E hd hz x i = ∑ j, E i j (x j) := rfl

end CastFlow
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
