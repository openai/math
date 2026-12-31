module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd


/-!
# Extending budget with penalties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} (C : R.Bundle) (Y Z : C.Cut) (h g τ : ℝ)

/-- Directed penalties on coefficient lattice. -/
def Margin (m : ℝ) : Prop :=
  ∀ W, C.d W ≤ ((g + τ * (h - rk W) + m * (gap Y W + gap W Z) : ℝ) : EReal)

theorem sum_identity {Λ : Type*} [Lattice Λ] [Ranked Λ]
    [MetricSpace Λ] [RankMetric Λ] (U V W : Λ) :
    gap U W + gap W V = (dist W U + dist W V + rk U - rk V) / 2 := by
  simp only [dist_eq_rdist, rdist, gap, inf_comm W]
  ring

variable {Y Z h g τ}

theorem Margin.penalty {m : ℝ} (p : Margin C Y Z h g τ m) (hm : 0 ≤ m) :
    Penalty C Y Z (m/2) (m/2) (g + τ*h + m/2 * (rk Y - rk Z)) (-τ) := by
  refine ⟨by positivity, by positivity, fun W => (p W).trans_eq (congrArg _ ?_)⟩
  rw [sum_identity]
  ring

variable [Coherent R]

private theorem usc (hy : C.d Y < ↑g) :
    ∀ᶠ m in atTop, ∀ W, C.d W ≤ ((g + m * dist Y W : ℝ) : EReal) := by
  have k : C.degree Y < ↑g := hy
  filter_upwards [(C.degree.tendsto_reg Y).eventually (ge_mem_nhds k),
    eventually_ge_atTop 0] with m h hm W
  rw [dist_comm, dist_eq_rdist]
  exact (C.degree.reg_le_iff hm Y g).mp (EReal.coe_le_coe_iff.mp h) W


variable {C} {ε : ℝ}

theorem Margin.single (Y) (hr : rk Z ≤ h) (hz : C.d Z ≤ ↑g) (hε : 0 < ε) :
    ∃ τ m, 0 < m ∧ Margin C Y Z h (g+ε) τ m := by
  have k := usc C (hz.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right g hε)))
  obtain ⟨m,hx,hm⟩ := (k.and (eventually_gt_atTop 0)).exists
  refine ⟨m,2*m,by positivity,fun W => (hx W).trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have : dist Z W = 2 * gap W Z + rk Z - rk W := by
    rw [dist_eq_rdist]; unfold rdist gap; rw [inf_comm]; ring
  rw [this]
  linarith only [mul_nonneg hm.le (gap_nonneg Y W), mul_le_mul_of_nonneg_left hr hm.le]

private theorem rd_usc (hy : C.Rational Y) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ W, C.Rational W → C.rd W ≤ C.rd Y + ε + m * dist Y W := by
  have hy' : C.d Y < ((C.rd Y + ε : ℝ) : EReal) := by
    rw [← hy.coe_rd]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)
  filter_upwards [usc C hy'] with m hm W hw
  exact EReal.coe_le_coe_iff.mp (hw.coe_rd.trans_le (hm W))


theorem Margin.interval (hyz : Y ≤ Z) (hy : C.Rational Y) (hz : C.Rational Z)
    (k : ∀ W, Y ≤ W → W ≤ Z → C.d W ≤ ((g + τ * (h - rk W) : ℝ) : EReal)) (hε : 0 < ε) :
    ∃ m, 0 < m ∧ Margin C Y Z h (g+ε) τ m := by
  obtain ⟨m,⟨p,q⟩,hm⟩ := (((rd_usc hy (half_pos hε)).and (rd_usc hz (half_pos hε))).and
    (eventually_gt_atTop 0)).exists
  refine ⟨m+|τ|, by positivity, fun W => ?_⟩
  by_cases hw : C.Rational W
  swap
  · rw [Bundle.d_eq_bot.mpr hw]
    exact bot_le
  rw [← hw.coe_rd, EReal.coe_le_coe_iff]
  have h₁ := hw.rd_super hz
  have h₂ := (hw.inf hz).rd_super hy
  rw [inf_assoc, inf_eq_right.mpr hyz] at h₂
  have h₃ := k (W ⊓ Z ⊔ Y) le_sup_right (sup_le inf_le_right hyz)
  rw [← ((hw.inf hz).sup hy).coe_rd, EReal.coe_le_coe_iff] at h₃
  have dx : dist Y (W ⊓ Y) = gap Y W := by
    simp [dist_eq_rdist, rdist, gap, inf_comm]
  have dy : dist Z (W ⊔ Z) = gap W Z := by
    simp [dist_eq_rdist, rdist, gap]
    linarith only [rk_sup_add_rk_inf W Z]

  have diff : rk (W ⊓ Z ⊔ Y) = rk W + gap Y W - gap W Z := by
    unfold gap
    rw [inf_comm Y]
    have e := rk_sup_add_rk_inf (W ⊓ Z) Y
    rw [inf_assoc, inf_eq_right.mpr hyz] at e
    linarith only [e]
  specialize p _ (hw.inf hy)
  specialize q _ (hw.sup hz)
  rw [dx] at p
  rw [dy] at q
  rw [diff] at h₃
  linarith only [h₁, h₂, h₃, p, q,
    mul_le_mul_of_nonneg_right (le_abs_self τ) (gap_nonneg W Z),
    mul_le_mul_of_nonneg_right (neg_le_abs τ) (gap_nonneg Y W)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
