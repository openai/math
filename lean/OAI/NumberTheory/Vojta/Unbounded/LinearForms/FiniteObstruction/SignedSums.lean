module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ConstantJet
import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Extension

/-!
# Encoding signed combinations

We arrange `r` before the digit parameter, then take the input heights
sufficiently large relative to field costs.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open Encoding Real NumberField

private theorem signed_house {L Axis : Type} [Field L] [NumberField L] [Fintype Axis]
    {B : ℝ} {z : Axis → 𝓞 L} {α : Axis → ℤ}
    (hc : Fintype.card Axis ≤ B) (ha : ∀ x, |α x| = 1)
    (hz : ∀ x (v : InfinitePlace L), v (z x : L) ≤ exp (2 * B)) (v : InfinitePlace L) :
    v (((∑ x, (α x : 𝓞 L) * z x : 𝓞 L) : L)) ≤ exp (3 * B) := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _x : Axis, exp (2 * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ha,
        Int.cast_one, one_mul]
      exact (v.norm_embedding_eq _).le.trans (hz x v)
    _ = (Fintype.card Axis : ℝ) * exp (2 * B) := by simp
    _ ≤ exp B * exp (2 * B) :=
      mul_le_mul_of_nonneg_right (hc.trans (by linarith [add_one_le_exp B])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem bump {L : Type} [Field L] [NumberField L]
    {s r : ℕ} {y : 𝓞 L} {J A B : ℝ} (e : Encoded s r y J A) (h : A ≤ B) :
    Encoded s r y J B := by
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, rest⟩ := e
  exact ⟨D, hs, H, hl, hu.trans h, p, hd, hn.trans (by gcongr), rest⟩

theorem light (h : Encoding.ConstantJetBound) {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : 0 < u) :
    ∃ r : ℕ, 0 < r ∧
    ∀ (k : ℝ), 0 < k → ∀ (Axis : Type) [Fintype Axis] [Nonempty Axis],
      ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L) (z : Axis → 𝓞 K) (H : ℝ),
        (∀ x, f (y x) = z x) →
        (∀ x (v : InfinitePlace L), v (y x : L) ≤ exp (2 * H / k)) →
        C * cost u L ≤ H →
        1 ≤ H / k ∧
          ∀ α : Axis → ℤ, (∀ x, |α x| = 1) →
            Encoded s r (∑ x, (α x : 𝓞 K) * z x) (3 * (H / k)) (H / k) := by
  obtain ⟨r, hr, A, hA, encode⟩ := h s hs u hu
  refine ⟨r, hr, ?_⟩
  intro k hk Axis _ _
  let n : ℝ := Fintype.card Axis
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := Axis)
  refine ⟨(A + n) * k, ?_⟩
  intro K L _ _ _ _ f y z H e house hh
  have cost₁ : 1 ≤ cost u L := one_le_cost L hu.le
  have hb : (A + n) * cost u L ≤ H / k := by
    rwa [le_div_iff₀ hk, mul_right_comm]
  have ha : A * cost u L ≤ H / k :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by linarith)) (by positivity)) hb
  have hc : n ≤ H / k :=
    (show n ≤ A + n by linarith).trans
      ((le_mul_of_one_le_right (by positivity) cost₁).trans hb)
  refine ⟨hn.trans hc, ?_⟩
  intro α hα
  simp_rw [← e, ← map_intCast f, ← map_mul, ← map_sum]
  apply encoded_map
  apply bump _ ha
  exact encode L _ _ (by linarith)
    (signed_house hc hα (by rwa [← mul_div_assoc]))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
