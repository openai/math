module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Hinge

/-!
One-shot sensing estimate for near optimizers
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Filter Topology
open scoped NNReal
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- A two-width measurement of distance to the optimizer. -/
def flash (φ : Degree L) (t : ℝ) (J : CutTilt L) (c : ℝ≥0) (u : L) :=
  hm φ t J + hm φ (t-c) J + c * rk u - 2 * hm φ t ((c,u)::J)

namespace flash

-- like Degree.capacity_probe, charging near-optimizer deficit
lemma probe (D : Degree L) (t : ℝ) (x : L) (w : ℝ) (h : ↑w ≤ D.reward t x)
    (b : L) (c : ℝ≥0) :
    w - c * gap x b ≤ (D.penalize b c).capacity ⊤ t ∧
    (D.penalize b c).capacity ⊤ t ≤ D.capacity ⊤ t - c * gap x b +
      D.capacity ⊤ (t-c) + c * rk x - w := by
  let E := D.penalize b c
  have hx : ↑(w - c * gap x b) ≤ E.reward t x := by
    rw [sub_eq_add_neg, EReal.coe_add, Degree.penalize_reward]
    exact add_le_add h le_rfl
  refine ⟨EReal.coe_le_coe_iff.mp (hx.trans (E.reward_le_capacity _ le_top)),
    E.capacity_le_of_reward fun y _ d hd => ?_⟩
  have hlo : E.reward t (y ⊓ x) ≤ ↑(D.capacity ⊤ (t-c) + c * rk (x ⊓ b)) := by
    have e := D.penalize_bonus b c (t-c) (y ⊓ x)
    rw [sub_add_cancel] at e
    rw [e, EReal.coe_add]
    exact add_le_add (D.reward_le_capacity _ le_top)
      (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right _ inf_le_right)) c.2))
  have hhi : E.reward t (y ⊔ x) ≤ ↑(D.capacity ⊤ t - c * gap x b) := by
    rw [Degree.penalize_reward, sub_eq_add_neg, EReal.coe_add]
    exact add_le_add (D.reward_le_capacity _ le_top)
      (EReal.coe_le_coe_iff.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (gap_mono_left le_sup_right _) c.2)))
  have hj := (add_le_add hd hx).trans
    ((E.reward_supermod t y x).trans (add_le_add hhi hlo))
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hj
  unfold gap at *
  linarith

lemma estimate (φ : Degree L) (t : ℝ) (J : CutTilt L) (c : ℝ≥0)
    {x : L} {w : ℝ} (h : ↑w ≤ (φ + J.charges).reward t x) (u : L) :
    |flash φ t J c u - c * rdist x u| ≤
      hm φ t J + hm φ (t-c) J + c * rk x - 2*w := by
  obtain ⟨l,g⟩ := probe _ _ _ _ h u c
  unfold flash hm rdist
  rw [Degree.add_charges_penalize]
  unfold gap at *
  rw [inf_comm u x]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma near (φ : Degree L) (t : ℝ) {J K : CutTilt L} (c : ℝ≥0) (u : L)
    {ε} (h : J.Near K ε) :
    flash φ t J c u ≤ flash φ t K c u + 4 * ε := by
  have g : CutTilt.Near ((c,u)::J) ((c,u)::K) ε := .cons h (by simp)
  unfold flash
  linarith [(abs_le.mp (hm.near φ t h)), (abs_le.mp (hm.near φ (t-c) h)),
    (abs_le.mp (hm.near φ t g))]

end flash
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
