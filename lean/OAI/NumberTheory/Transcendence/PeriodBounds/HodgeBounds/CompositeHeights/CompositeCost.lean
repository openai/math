module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeRecipe
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost

/-!
# Knot price

Bounded-depth combinations, including sums, of uniform `Quote`
matrices.
-/

public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux

variable {J K : Type} [Fintype J] [Field K]
variable {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* Arith.completedAt v}
  {h : J → ℝ} {m : J → ℤ} {b : ℝ}

lemma Knot.price {P : Leaves (Puiseux J K)} {n : ℕ}
    (hm : 0 ≤ m) (hb : infinity v ≤ b) (hh : 0 ≤ h)
    (cost : ∀ {X : Type} [Fintype X] [DecidableEq X] (g : Matrix X X (Puiseux J K)),
      P g → Quote e v σ h m b g)
    {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux J K)}
    (hg : Knot P n g) :
    Quote e v σ h ((2^n : ℕ) • m) ((2^n : ℕ) • b) g := by
  have b0 := (infinity_nonneg v).trans hb
  have hi (n : ℕ) : (2:ℕ)^n ≠ 0 := pow_ne_zero _ (by decide)
  induction hg <;> try rw [pow_succ, mul_two, add_nsmul, add_nsmul]
  case seed h =>
    exact (cost _ h).mono le_rfl hh (le_self_nsmul hm (hi _)) (le_self_nsmul b0 (hi _))
  case perm s => exact (quote_pmat s).mono le_rfl hh (nsmul_nonneg hm _) (nsmul_nonneg b0 _)
  case single i j => exact (quote_single i j).mono le_rfl hh (nsmul_nonneg hm _) (nsmul_nonneg b0 _)
  case zero => exact quote_zero
  case neg _ ih =>
    exact ih.neg.mono le_rfl hh (le_add_of_nonneg_right (nsmul_nonneg hm _))
      (le_add_of_nonneg_right (nsmul_nonneg b0 _))
  case add _ _ ih ig =>
    exact (ih.add_same ig).mono le_rfl hh (le_add_of_nonneg_right (nsmul_nonneg hm _))
      (add_le_add le_rfl (hb.trans (le_self_nsmul b0 (hi _))))
  case mul _ _ ih ig => exact ih.mul ig
  case kron _ _ ih ig => exact ih.kron ig
  case reindex _ _ ih =>
    exact (ih.reindex ..).mono le_rfl hh (le_add_of_nonneg_right (nsmul_nonneg hm _))
      (le_add_of_nonneg_right (nsmul_nonneg b0 _))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
