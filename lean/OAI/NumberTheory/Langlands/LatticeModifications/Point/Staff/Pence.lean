module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Side

/-! Taking pie budget equal to stretch D suffices for errors/dispenser margin. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter
variable {b : Buffet}

structure Pence (b : Buffet) : Prop extends b.Good where
  low : 1 ≤ b.B / b.Z
  wage : b.W ≤ b.D
  salary : 1 ≤ b.salary
  vault : 1 ≤ b.B * b.cap

namespace Pence
variable (h : Pence b)
include h

lemma rich : 1 ≤ b.D := one_le_two.trans h.time

lemma coin : b.D⁻¹ ≤ b.δ^2 / 4 := by
  rw [inv_le_comm₀ h.depth (by have := h.δ; positivity)]
  refine le_trans ?_ (show (b.B^(b.n+1))^2*b.B^2 ≤ b.D from ?_)
  · rw [inv_div,div_eq_mul_inv,← inv_pow, Buffet.δ, ← inv_pow, inv_inv,
      mul_comm 4]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.largeB 2))
      (sq_nonneg _)
  · rw [← pow_mul, ← pow_add, show (b.n+1)*2+2 = 2*b.n+4 by omega]
    exact le_rfl

lemma error (ρ : ℝ) (p : 0 < ρ) :
    ρ/b.D + ρ/b.D ≤ b.δ^2 * b.ask ρ := by
  rw [Buffet.ask, mul_left_comm _ ρ, div_eq_mul_inv, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ p.le
  apply le_trans _ (le_mul_of_one_le_right (sq_nonneg b.δ) h.salary)
  linarith only [h.coin, sq_nonneg b.δ]


lemma cash {d : ℝ} (nn : 0 ≤ d) (le : d ≤ b.W) :
    (1 + b.D⁻¹) * (d * (1-b.δ/3)) ≤ b.W := by
  rw [mul_left_comm]
  apply le_trans _ le
  apply mul_le_of_le_one_right nn
  linarith only [h.coin, h.δ, mul_nonneg (inv_nonneg.mpr h.depth.le) h.δ.le,
    mul_le_of_le_one_right h.δ.le (h.tiny.trans (by norm_num) : b.δ ≤ 1)]

omit h in
lemma eventually_scale (g : b.Clean) : ∀ᶠ y in atTop, Pence (b.scale y) := by
  have sal : Tendsto (fun y => y*b.hot) atTop atTop := tendsto_id.atTop_mul_const g.hot
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop b.Z,eventually_ge_atTop b.q,
    sal.eventually (eventually_ge_atTop 1), eventually_ge_atTop b.N⁻¹]
    with y y2 yz yq yh ym
  have hb : (b.scale y).Good := ⟨⟨g.count,g.tension,g.hot,g.room,g.large,g.width⟩,y2⟩
  refine ⟨hb,(one_le_div g.tension).mpr yz,?_,yh,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right yq hb.B.le)
      (le_trans (sq y).ge (pow_le_pow_right₀ (one_le_two.trans y2) (show 2 ≤ 2*b.n+4 by omega)))
  · rw [Buffet.cap, ← mul_assoc]
    apply one_le_mul_of_one_le_of_one_le
    · exact (inv_le_iff_one_le_mul₀ g.count).mp ym
    · exact le_add_of_nonneg_of_le (mul_nonneg g.tension.le (zero_le_one.trans g.width))
        (one_le_two.trans hb.time)

end Pence
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
