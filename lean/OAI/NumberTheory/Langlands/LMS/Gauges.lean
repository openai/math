module

public import OAI.NumberTheory.Langlands.LMS.Data
import OAI.NumberTheory.Langlands.LMS.DyadicTail

/-!
# Every centered point has uniform replication bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

lemma Centered.fits [DyadicKMAPI.{0}] {x : S A} (hx : S.Centered x) :
    ∃ g : Gauge, g.Fits x := by
  let δ (ε : ℝ) := if 0 < ε then ε else 1
  choose H hpos h using fun ε => S.dyadic_tail x hx (ε := δ ε) (by
    unfold δ
    split <;> positivity)
  exact ⟨⟨_, dist_nonneg, H, fun ε => (hpos ε).le⟩, le_rfl, fun ε hε k =>
    by simpa only [δ, ite_eq_left hε] using h ε k⟩

lemma Gauge.fits_zero (g : Gauge) : g.Fits (0 : S A) where
  norm := (dist_self _).trans_le g.nonneg
  tail ε hε k := by
    have he : S.dyadic (0 : S A) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change S.mul (S.dyadic _ k) (S.dyadic _ k) = _
        rw [ih]
        exact S.mul_zero_zero ..
    refine (tail₂_antitone _ _ (mul_nonneg (g.cutoff_nonneg ε) (Real.sqrt_nonneg _))).trans ?_
    rw [tail₂_zero, he, ← dist_eq_d₂, dist_self]
    positivity

end OAI.NumberTheory.Langlands.LMS
