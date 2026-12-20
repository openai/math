module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Spot
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Good
variable (g : Good K p) (v : Spot K (some p))
include g

lemma ψ_inv_pi : v.ψ ((v.pi : v.F)⁻¹) ≠ 1 := by
  have hc : ¬ p.val ∣ v.deg :=
    fun h => (v.deg_le.trans_lt g.large).not_ge (Nat.le_of_dvd v.deg_pos h)
  have hd : ‖(v.deg : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (p.prop.coprime_iff_not_dvd.mpr hc)
  have : (v.pi : v.F)⁻¹ =
      algebraMap (Ground (some p)) v.F ((p.val : Ground (some p))⁻¹) := by simp
  rw [this,v.ψ_scalar,Ne,Ground.ψ_some_one]
  change ¬ ‖(v.deg : ℚ_[p]) * (p.val : ℚ_[p])⁻¹‖ ≤ 1
  rw [norm_mul,hd,one_mul,norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero))]
  exact Padic.norm_p_lt_one.not_ge

lemma conductor (x : v.F) :
    (∀ y, ‖y‖ ≤ 1 → v.ψ (x*y) = 1) ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    by_contra! hx
    have nx := norm_pos_iff.mp (zero_lt_one.trans hx)
    have i : ‖x⁻¹‖ ≤ ‖(v.pi : v.F)‖ := by
      rw [Spot.coe_pi,← g.bound,norm_inv]
      exact inv_lt_one_of_one_lt₀ hx
    have := h (x⁻¹ / (v.pi : v.F))
      (by rw [norm_div]; exact div_le_one_of_le₀ i (norm_nonneg _))
    rw [← mul_div_assoc,mul_inv_cancel₀ nx,one_div] at this
    exact g.ψ_inv_pi v this
  · intro hx y hy
    apply v.ψ_of_norm_le_one
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy

end Good
end OAI.NumberTheory.RankCircuits.LT
