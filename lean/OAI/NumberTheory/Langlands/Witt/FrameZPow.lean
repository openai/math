module

public import OAI.NumberTheory.Langlands.Witt.Frame.FrameMap

/-! # Integral powers of Frobenius on the frame ring -/

public section

namespace OAI.NumberTheory.Langlands.Witt

private lemma all_int {P : ℤ → Prop} (base : P 0)
    (step : ∀ i, P (1+i) ↔ P i) (i : ℤ) : P i := by
  induction i using Int.induction_on with
  | zero => exact base
  | succ i ih => rw [add_comm, step]; exact ih
  | pred i ih => rw [← step, add_comm, sub_add_cancel]; exact ih

variable {p : ℕ} [Fact p.Prime]
  {K : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

namespace Frame

lemma frob_zpow_mem_ideal (i : ℤ) {x : Frame p K} {s : ℝ} :
    (frob ^ i) x ∈ ideal p K ((p:ℝ)^i*s) ↔ x ∈ ideal p K s := by
  induction i using all_int with
  | base => rw [zpow_zero, zpow_zero, one_mul]; rfl
  | step i =>
    have hp : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)).ne'
    rw [zpow_add, zpow_add₀ hp, zpow_one, zpow_one, mul_assoc]
    exact iff_congr frob_mem_ideal Iff.rfl

lemma frob_zpow_algebraMap (i : ℤ) (x : WittVector p (unitBall K)) :
    (frob ^ i) (algebraMap _ (Frame p K) x) =
      algebraMap _ (Frame p K) ((Witt.frob ^ i) x) := by
  induction i using all_int with
  | base => rw [zpow_zero, zpow_zero]; rfl
  | step i =>
    rw [zpow_add, zpow_add, zpow_one, zpow_one]
    change frob ((frob ^ i) (algebraMap _ (Frame p K) x)) =
      algebraMap _ _ (Witt.frob ((Witt.frob ^ i) x)) ↔ _
    rw [← frob_algebraMap, frob.injective.eq_iff]

end Frame

lemma frob_zpow_mem_bracket (i : ℤ) {x : WittVector p (unitBall K)} {s : ℝ} :
    (frob ^ i) x ∈ bracket p K ((p:ℝ)^i*s) ↔ x ∈ bracket p K s := by
  rw [← Frame.algebraMap_mem_ideal, ← Frame.frob_zpow_algebraMap,
    Frame.frob_zpow_mem_ideal, Frame.algebraMap_mem_ideal]

end OAI.NumberTheory.Langlands.Witt
