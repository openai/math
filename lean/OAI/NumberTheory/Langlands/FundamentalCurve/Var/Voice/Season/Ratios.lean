module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Flight

/-!
# Fare ratios
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)

/-- Critical payout for spire at left pivot (conditioned on bank). -/
abbrev coupons : J.pos → Portion M :=
  fun _ => .inl (Arc.tip R ε s.t • M.eye Unit)

lemma coupons_len :
    D.paylen (c.p m) s.coupons = M.crop J.pos (Arc.tip R ε s.t) := by
  have h := s.toYear.Rp
  have k := s.ep
  have l := s.speed
  exact D.spire_len _ _ (by unfold Arc.tip; positivity) s.tip

lemma p_fare {r} (hr : 0 < r) :
    D.L.fare (c.p m) (s.before r) = M.crop J.pos (s.t^2*r) :=
  D.spire_fare _ _ (mul_pos (pow_pos s.speed _) hr) (M.resp_pre ..)

lemma rateL :
    M.crop J.pos (R+ε) * D.rate (c.p m) s.coupons (s.before R) = M.crop J.pos ε := by
  rw [Arc.rate,s.coupons_len,s.p_fare s.toYear.Rp]
  have h := s.toYear.Rp
  have k := s.ep
  have l := s.speed
  rw [← mul_div_assoc, div_eq_iff (by unfold ModeAlg.crop; positivity)]
  unfold ModeAlg.crop Arc.tip
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity),
    mul_div_cancel₀ _ (by positivity), mul_comm _ ε]

lemma rateR :
    D.rate (c.p m) s.coupons (s.before (1-ε)) ≤ (1+μ) * M.crop J.pos ε := by
  rw [Arc.rate,s.coupons_len,s.p_fare s.ep']
  have h := s.toYear.Rp
  have k := s.ep
  have k' := s.ep'
  have l := s.speed
  rw [div_le_iff₀ (by unfold ModeAlg.crop; positivity)]
  have ha : M.crop J.pos (s.t^2 * (1 - ε)) = M.crop J.pos (s.t^2) * M.crop J.pos (1-ε) :=
    Real.mul_rpow (by positivity) k'.le
  rw [ha,mul_mul_mul_comm, -- now (1+μ) * t² * (ε * right)
    mul_comm (M.crop J.pos ε), mul_mul_mul_comm]
  refine le_trans ?_ (le_mul_of_one_le_left (by unfold ModeAlg.crop; positivity) s.tight)
  unfold ModeAlg.crop Arc.tip
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have := M.a_pos
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), mul_add,mul_right_comm _ R]
  exact le_add_of_nonneg_right (by positivity)

end Season
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
