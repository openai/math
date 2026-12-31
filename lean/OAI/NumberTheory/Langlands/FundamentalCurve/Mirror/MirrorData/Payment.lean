module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Data
public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.Degree.DegreeReg

/-!
# Vertex payments and regularized degree

Numerical estimate combining a vertical mass bound after stripping off
zeros with the vertex costs assessed *before* stripping.

At the cut Y queried by horizontal leakage, vertical checks (of mass
`2H`) create a penalty `H rdist(_,Y)` at net width `H`. The cost
bound before stripping tests a slightly higher net width, hence a
possibly different optimizer `Z`. Nevertheless a slightly smaller
penalty in the *target* estimate absorbs this difference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open scoped NNReal
open Filter

variable {L V : Type} [CompleteLattice L] [Ranked L]

variable {I : Type} [Fintype I]

/-- Payment capacity at vertices. -/
def payment (t : I → ℝ≥0) (F : I → L) (W : L) : ℝ :=
  ∑ i, t i * rk (W ⊓ F i)

theorem payment_sub_le (t : I → ℝ≥0) (F : I → L) (Z W : L) :
    payment t F Z - payment t F W ≤
      (∑ i, (t i : ℝ)) * rdist Z W := by
  rw [payment, payment, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (t i).2
  apply ((abs_le.mp (abs_rk_sub_le_rdist ..)).2).trans
  have := rdist_sup_add_rdist_inf Z (F i) W (F i)
  rw [rdist_self, add_zero] at this
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans this

variable [CutOK L] (M : MirrorData L V)

theorem tilted_apply (y : V) (t : I → ℝ≥0) (F : I → L) (W : L) :
    M.tilted y t F W = M.d y W + ↑(payment t F W) := by
  rw [tilted, Degree.add_apply, payment, Degree.sum_apply]
  congr 1
  simp only [Degree.smul_apply, Degree.cut_apply, ← EReal.coe_mul]
  exact (map_sum (show ℝ →+ EReal from ⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩)
    (fun i => t i * rk (W ⊓ F i)) Finset.univ).symm

@[simp] theorem tilted_ne_bot (y : V) (t : I → ℝ≥0) (F : I → L) (W : L) :
    M.tilted y t F W ≠ ⊥ ↔ M.d y W ≠ ⊥ := by
  rw [tilted_apply, EReal.add_ne_bot_iff, and_iff_left (EReal.coe_ne_bot _)]

/-- Tilt due to vertical checks. -/
def checked (y : V) (H : ℝ≥0) (Y : L) : Degree L :=
  M.d y + (2*H) • Degree.cut Y

private theorem lower_at_opt (y : V) (t : I → ℝ≥0) (F : I → L)
    {H : ℝ≥0} {Y : L} {h : ℝ} (hh : 0 ≤ h)
    {z : ℝ} {W : L} (hw : (M.checked y H Y).IsOpt z W) :
    (M.checked y H Y).profit z + (z-H)*rk W +
      payment t F W + (H-h)*rdist W Y ≤
      H*rk Y + (M.tilted y t F).reg h Y := by
  let a : ℝ := 2*H*rk (W ⊓ Y)
  have ck : M.d y W + ↑a = M.checked y H Y W := by
    simp [a, checked, EReal.coe_mul]
  have bd := add_le_add ((M.tilted y t F).le_reg_add hh Y W)
    (le_refl (a : EReal))
  rw [tilted_apply, add_right_comm, ck, hw.degree_eq, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at bd
  have d : rdist W Y = rk W - rk (W ⊓ Y) + (rk Y - rk (W ⊓ Y)) := by
    rw [rdist, gap, gap, inf_comm Y W]
  dsimp [a] at bd
  rw [d] at bd ⊢
  linarith only [bd]

theorem payment_bound (y : V) (t : I → ℝ≥0) (F : I → L)
    {H : ℝ≥0} {Y : L} {h p : ℝ} (hh : 0 ≤ h)
    (hp : (∑ i, (t i : ℝ)) ≤ p) (hH : h + 2*p ≤ H)
    {Z : L} (hz : (M.checked y H Y).IsOpt (H-p) Z) :
    (M.checked y H Y).profit H + payment t F Z ≤
      H*rk Y + (M.tilted y t F).reg h Y := by
  obtain ⟨W,hw⟩ := (M.checked y H Y).exists_isOpt H
  have hp' : 0 ≤ p := le_trans (Finset.sum_nonneg (fun i _ => (t i).2)) hp
  have h1 := M.lower_at_opt y t F hh hw
  have h2 := M.lower_at_opt y t F hh hz
  have cost := (payment_sub_le t F Z W).trans
    (mul_le_mul_of_nonneg_right hp (rdist_nonneg Z W))
  have widen := mul_le_mul_of_nonneg_left ((abs_le.mp (abs_rk_sub_le_rdist Z W)).2) hp'
  have cover : 2*p*rdist Z W ≤ (H-h)*(rdist Z Y + rdist W Y) := by
    rw [rdist_comm W]
    exact mul_le_mul (by linarith only [hH]) (rdist_triangle ..)
      (rdist_nonneg ..) (by linarith only [hH,hp'])
  linarith only [h1,h2, hw.secant (H-p), cost, widen, cover]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
