module

public import OAI.Optimization.Langlands.CellProfit
public import OAI.NumberTheory.Langlands.FuelBand
public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.Optimization.Langlands.Soft
import OAI.NumberTheory.Langlands.FuelChain

/-! # Computing interval profits with two penalties -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Optimization.Langlands

open Filter Topology
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]

def surrogate (p : L → Prop) (d : L → ℝ) (a b : L) (t : ℝ) (N : ℝ≥0) : ℝ :=
  rawProfit p (d + CutTilt.bonus [(N,a),(N,b)]) (t+N) -
    N*rk a - d a + t*rk a

def Cushion (p : L → Prop) (d : L → ℝ) (a : L) (ε k : ℝ) :=
  ∀ x, p x → d x ≤ d a + ε + k*rdist x a

variable [CutOK L] {p : L → Prop} {d : L → ℝ} {a b : L}

theorem IsRaw.cell_le_surrogate (h : IsRaw p d) (hab : a ≤ b) (ha : p a) (hb : p b) (t N) :
    cellProfit p d hab t ≤ surrogate p d a b t N := by
  apply (h.cell hab ha hb).profit_le
  rintro ⟨x,hx,gx⟩ (g : p x)
  have v := (h.tilt [(N,a),(N,b)]).net_le g (t+N)
  simp only [CutTilt.bonus_cons,CutTilt.bonus_nil, Pi.add_apply, inf_eq_right.mpr hx,
    inf_eq_left.mpr gx] at v
  simp only [surrogate,cellD,RankIcc.rk_eq]
  linarith

theorem GoodRaw.surrogate_upper (h : GoodRaw p d) (hab : a ≤ b) (ha : p a) (hb : p b)
    {ε j k : ℝ} (ca : Cushion p d a ε j) (cb : Cushion p d b ε k)
    {N : ℝ≥0} {t : ℝ} (hj : j+t ≤ N) (hk : k-t ≤ N) :
    surrogate p d a b t N ≤ cellProfit p d hab t + 2*ε := by
  rw [surrogate, ← le_sub_iff_add_le, sub_le_iff_le_add, sub_le_iff_le_add]
  apply (h.toIsRaw.tilt _).profit_le
  intro x hx
  have low := ca _ (h.inf hx ha)
  rw [rdist_of_le inf_le_right] at low
  have high := cb _ (h.sup (h.sup hx ha) hb)
  rw [rdist_comm, rdist_of_le le_sup_right] at high
  let z : RankIcc hab := ⟨(x ⊔ a) ⊓ b,le_inf le_sup_right hab,inf_le_right⟩
  have mid : d ((x ⊔ a) ⊓ b) - d a - t*(rk ((x ⊔ a) ⊓ b) - rk a) ≤
      cellProfit p d hab t :=
    (h.toIsRaw.cell hab ha hb).net_le (x := z) (h.inf (h.sup hx ha) hb) t
  have q : rk (x ⊔ a ⊔ b) - rk b = rk x - rk (x ⊓ b) := by
    rw [sup_assoc,sup_eq_right.mpr hab]
    exact (gap_eq x b).symm
  simp only [CutTilt.bonus_cons,CutTilt.bonus_nil, Pi.add_apply]
  have da := sub_nonneg.mpr (rk_mono (show x ⊓ a ≤ a from inf_le_right))
  have db := sub_nonneg.mpr (rk_mono (show b ≤ x ⊔ a ⊔ b from le_sup_right))
  linarith [h.supermod hx ha,h.supermod (h.sup hx ha) hb,
    mul_le_mul_of_nonneg_right hj da, mul_le_mul_of_nonneg_right hk db,
    congrArg (fun r => (N:ℝ)*r) q,
    congrArg (fun r => t*r) (rk_sup_add_rk_inf x a),
    congrArg (fun r => t*r) (rk_sup_add_rk_inf (x ⊔ a) b)]

theorem GoodRaw.surrogate_limit (h : GoodRaw p d)
    (D : Degree L) (hd : ∀ x, p x → D x = d x)
    (hab : a ≤ b) (ha : p a) (hb : p b) (t : ℝ) :
    Tendsto (surrogate p d a b t) atTop (𝓝 (cellProfit p d hab t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have c (x) (hx : p x) : ∃ k, Cushion p d x (ε/3) k := by
    obtain ⟨k,-,g⟩ := soft_upper D.usc D.bounded (show D x < ↑(d x + ε/3) by
      rw [hd _ hx, EReal.coe_lt_coe_iff]; linarith)
    exact ⟨k, fun y hy => EReal.coe_le_coe_iff.mp (by rw [← hd y hy]; exact (g y).le)⟩
  obtain ⟨j,u⟩ := c a ha
  obtain ⟨k,v⟩ := c b hb
  filter_upwards [eventually_ge_atTop (max (j+t) (k-t)).toNNReal] with N hN
  rw [Real.toNNReal_le_iff_le_coe, max_le_iff] at hN
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h.cell_le_surrogate hab ha hb t N))]
  linarith [h.surrogate_upper hab ha hb u v hN.1 hN.2]

end OAI.NumberTheory.Langlands
