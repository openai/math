module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Visible
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Faith

/-! Compressed high (two-tape) marker tests. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

theorem faith_dual [WindowUp] [EvalRank] (n) :
    (d.dual n).Faith d.q d.P d.U d.σ :=
  d.faith_passive n (d.neutral _) (d.rank_pos _)

def stockCell (U : Set d.M) (i : Probe.Index) : d.stock.Cut :=
  d.cell d.w (d.g.E.shift i.2) U

def stockMass (U) := d.g.E.mass * d.σ.real U

theorem rk_stockCell {U} (h : MeasurableSet U) (i) : rk (d.stockCell U i) = d.stockMass U := by
  simpa only [stockCell, stockMass, cell, mass_shift] using d.rk_cell (d.Efit i.2) h

/-- Approximation of a high passive marker event, paid. -/
structure Bin (κ : ℝ) (U : Set d.M) where
  Z : Probe.Index → d.stock.Cut
  budget : ℝ
  κpos : 0 < κ
  meas : MeasurableSet U
  budget_nn : 0 ≤ budget
  good : ∀ᶠ i in d.q.flt, rdist (d.stockCell U i) (Z i) ≤ κ ∧
    Paid d.stock (Z i) (budget * Probe.scale i)

theorem bin {κ} (pos : 0 < κ) {U} (h : MeasurableSet U) : Nonempty (d.Bin κ U) := by
  obtain ⟨M, hM⟩ := (d.v.cheap d.w).right d.g.rat (by simpa only [mass_shift] using d.Efit 0) h _ pos
  have he : ∀ᶠ i in d.q.flt, ∃ Z,
      rdist (d.stockCell U i) Z ≤ κ ∧ Paid d.stock Z (max M 0 * Probe.scale i) := by
    refine Probe.eventually_iff.mpr (.of_forall fun k => ?_)
    filter_upwards [hM] with n hn
    obtain ⟨Z, -, c, p⟩ := hn
    exact ⟨Z, (rdist_comm ..).trans_le c, p.mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le)⟩
  obtain ⟨s, hs, e⟩ := eventually_iff_exists_mem.mp he
  choose! Z hZ using e
  exact ⟨⟨Z, max M 0, pos, h, le_max_right .., eventually_iff_exists_mem.mpr ⟨s,hs,hZ⟩⟩⟩

abbrev sche (n) := d.q.schedule (d.duet n)

namespace Bin

variable {d} {κ : ℝ} {U U' : Set d.M}
variable (z : d.Bin κ U) (z' : d.Bin κ U') (n : ℕ) (N : Set d.M)

def test (i : Probe.Index) : (d.duet n).Cut :=
  (d.anchor n N i).tensor (z.Z i)

abbrev gain := (d.sche n).delta (z.test n N)

theorem le_anchor (i) : z.test n N i ≤ (d.dual n).anchor d.q N i := by
  rw [SlotTape.anchor, SlotTape.cell_passive, up_apply]
  exact Sb.tensor_mono le_rfl le_top

theorem valid : (d.dual n).Test d.q (z.test n N) := by
  filter_upwards [d.anchor_fit n] with i fit
  rw [SlotScalar.highSlot, SlotTape.slot_passive, up_apply]
  exact Sb.tensor_mono ((d.valid n).cell_le fit N) le_top

variable {N}

theorem affordable (meas : MeasurableSet N) :
    d.q.Affordable (d.duet n) (z.test n N)
      (d.width n * d.σ.real N * (d.stockMass U + κ) + z.budget) := by
  intro ε he
  let t := d.stockMass U + κ
  have tp : 0 < t := add_pos_of_nonneg_of_pos
    (mul_nonneg d.g.E.mass_pos.le measureReal_nonneg) z.κpos
  filter_upwards [(d.v.cheap n).efficient meas (ε / t) (by positivity),
    z.good, d.anchor_fit n] with i ho hz fit
  obtain ⟨X, x, c, p⟩ := ho
  rw [d.rank_width] at p
  have xr := (rk_mono x).trans_eq (d.rk_slot fit.le)
  have zr : rk (z.Z i) ≤ t := by
    have h := (abs_rk_sub_le_rdist ..).trans hz.1
    rw [d.rk_stockCell z.meas, abs_le] at h
    unfold t
    linarith
  have ms := (d.q.high i).mass_pos
  refine ⟨X.tensor (z.Z i), ?_, (p.tensor hz.2).mono ?_⟩
  · rw [dist_eq_rdist, rdist_comm, rdist, test, d.gap_tensor_left,
      d.gap_tensor_left, ← add_mul]
    apply (mul_le_mul c zr (rk_nonneg _) (by positivity)).trans
    rw [mul_right_comm, div_mul_cancel₀ _ tp.ne']
  · have nonneg := mul_nonneg (d.width_pos n).le (measureReal_nonneg (μ := d.σ) (s := N))
    apply (add_le_add (mul_le_mul_of_nonneg_left zr
      (mul_nonneg (add_nonneg nonneg (by positivity)) (d.q.beta_pos i).le))
      (mul_le_mul_of_nonneg_left xr (mul_nonneg z.budget_nn (Probe.scale_pos _).le))).trans
    rw [mul_right_comm, add_mul _ (ε / t), div_mul_cancel₀ _ tp.ne']
    exact le_of_eq (by unfold t Probe.beta; ring)


theorem rk_savings (hd : Disjoint U U') :
    ∀ᶠ i in d.q.flt, d.stockMass U + d.stockMass U' - 2 * κ ≤ rk (z.Z i ⊔ z'.Z i) := by
  filter_upwards [z.good,z'.good] with i h h'
  have k : rdist (d.stockCell (U ∪ U') i) (z.Z i ⊔ z'.Z i) ≤ κ + κ := by
    rw [stockCell, cell, ((d.T d.w).mark _).cell_union z.meas z'.meas]
    exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans <|
      (rdist_sup_add_rdist_inf ..).trans (add_le_add h.1 h'.1)
  have b := (abs_rk_sub_le_rdist ..).trans k
  rw [d.rk_stockCell (z.meas.union z'.meas), stockMass, measureReal_union hd z'.meas,
    mul_add, abs_le] at b
  unfold stockMass
  linarith

variable [WindowUp] [EvalRank]

private theorem le_cap (hd : Disjoint U U') (meas : MeasurableSet N) :
    d.width n * (d.σ.real N * (d.stockMass U + d.stockMass U' - 2 * κ)) ≤
      (d.sche n).cap (z.test n N ⊔ z'.test n N) := by
  let f := z.test n N ⊔ z'.test n N
  have t : (d.dual n).Test d.q f := by
    filter_upwards [z.valid n N, z'.valid n N] with i a b
    exact sup_le a b
  apply le_trans _ ((d.faith_dual n).laws.le_cap t)
  apply mul_le_mul_of_nonneg_left _ (d.width_pos _).le
  apply ge_of_tendsto ((d.faith_dual n).laws.density t)
  filter_upwards [d.anchor_fit n, z.rk_savings z' hd] with i fit save
  unfold f
  rw [Pi.sup_apply, test, test, ← Sb.tensor_sup, Sb.rk_tensor, anchor, cell,
    d.rk_cell fit meas, mul_assoc, mul_div_cancel_left₀ _ (d.q.high i).mass_pos.ne']
  exact mul_le_mul_of_nonneg_left save measureReal_nonneg

theorem isGain (N) : Delta.Gain (z.gain n N) :=
  (d.faith_dual n).laws.reg.delta_gain _

theorem bound (meas : MeasurableSet N) (X) : z.gain n N X ≤ d.σ.real N * rk X :=
  ((d.faith_dual n).laws.reg.delta_mono (.of_forall (z.le_anchor n N)) X).trans
    ((d.faith_dual n).bound meas X)

theorem paired (hd : Disjoint U U') (meas : MeasurableSet N) (X Y) :
    z.gain n N X + z'.gain n N Y ≤ d.σ.real N * rk (X ⊔ Y) +
      (4 * κ * d.width n * d.σ.real N + z.budget + z'.budget) := by
  have v := (d.faith_dual n).laws
  apply (v.reg.delta_add (z.test n N) (z'.test n N) X Y).trans
  apply add_le_add
  · exact (v.reg.delta_mono (.of_forall fun i => sup_le
      (z.le_anchor n N i) (z'.le_anchor n N i)) _).trans ((d.faith_dual n).bound meas _)
  · have a := v.cap_le (z.valid n N) (z.affordable n meas)
    have b := v.cap_le (z'.valid n N) (z'.affordable n meas)
    have c := z.le_cap z' n hd meas
    linear_combination a + b + c

end Bin

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
