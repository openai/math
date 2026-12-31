module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI

/-! # Joint convexity in placements and scores -/

namespace OAI.NumberTheory.Langlands.Tensor.Price.Law

private theorem mul_add_coe (r : ℝ) (x y : WithBot ℝ) :
    (r : WithBot ℝ) * (x + y) = r * x + r * y := by
  rcases eq_or_ne r 0 with rfl | h
  · simp
  cases x <;> cases y <;> simp [h, ← WithBot.coe_mul, ← WithBot.coe_add, mul_add]

public theorem score_convex [ScoreAPI] [PlacementAPI]
    {X K} [Field K] {p : Price X K} {τ}
    (hp : p.Law τ) (hτ : τ.side = 0)
    {Y α} [Finite α] {A : Format Y α} (t : α → K) {σ ψ}
    (hσ : A.LocalSum σ) (hψ : A.LocalSum ψ) (x y z : Y → X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : ∀ i, p.gap τ (x i) (z i) = b * p.gap τ (x i) (y i))
    (hy : ∀ i, p.gap τ (z i) (y i) = a * p.gap τ (x i) (y i)) :
    p.score (A.map z) t (fun i => a * σ i + b * ψ i) ≤
      ↑a * p.score (A.map x) t σ + ↑b * p.score (A.map y) t ψ := by
  apply (hp.score.sector z t ((hσ.mul a).add (hψ.mul b)) _).mpr
  intro ι _ _ j
  have h₁ := (hp.score.sector x t hσ _).mp le_rfl j
  have h₂ := (hp.score.sector y t hψ _).mp le_rfl j
  let B := Format.pi fun _ : ι => A
  let u := (A.sector j).indicator fun k => ∏ᶠ i, t (k i)
  have fmt (w : Y → X) : (Format.pi fun _ : ι => A.map w) = B.map w := by
    ext x' i k
    exact ⟨fun h y' e l => h l y' e, fun h l y' e => h y' e l⟩
  rw [fmt] at h₁ h₂ ⊢
  have hs :
      ∑ᶠ i, (a * σ (j i) + b * ψ (j i)) =
        a * ∑ᶠ i, σ (j i) + b * ∑ᶠ i, ψ (j i) := by
    rw [finsum_add_distrib, mul_finsum, mul_finsum] <;> exact Set.toFinite _
  apply (add_le_add_left (hp.eval_convex hτ B u x y z ha hb hab hx hy) _).trans
  rw [hs, WithBot.coe_add, WithBot.coe_mul, WithBot.coe_mul,
    add_add_add_comm, ← mul_add_coe, ← mul_add_coe]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (WithBot.coe_nonneg.mpr ha))
    (mul_le_mul_of_nonneg_left h₂ (WithBot.coe_nonneg.mpr hb))).trans
  rw [mul_left_comm, mul_left_comm (b : WithBot ℝ),
    ← WithBot.coe_natCast, ← mul_add_coe]

end OAI.NumberTheory.Langlands.Tensor.Price.Law
