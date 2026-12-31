module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Round
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fee area over thresholds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

namespace Round
variable {C : Ac} [Tensor C] {S T : WireSys C} [T.Independent]
  {X Y : C} {G : Type*} [MeasurableSpace G]
  {f : S.Emb T} {u : T.Label X G} (r : Round f u Y) (hc : f.range.AttainClosed)
  (L : S.pred X → ℝ) (hL : ∀ x y, L x - L y ≤ dist x y)

local notation "I" => Icc (0 : ℝ) 1

def area : ℝ := ∫ b in I, L (r.cell hc b)

include hL in
private lemma anti : Antitone fun b => L (r.cell hc b) + rk (r.cell hc b) := by
  intro a b hab
  have h := hL (r.cell hc b) (r.cell hc a)
  rw [dist_eq_rdist, rdist_of_le (r.antitone_cell hc hab)] at h
  linarith

include hL in
lemma meas_fee : Measurable (fun b => L (r.cell hc b)) := by
  have h : Antitone fun b => rk (r.cell hc b) := fun _ _ e ↦ rk_mono (r.antitone_cell hc e)
  rw [show (fun b => L (r.cell hc b)) = (fun b => L (r.cell hc b) + rk (r.cell hc b)) -
    fun b => rk (r.cell hc b) by ext; simp]
  exact (r.anti hc L hL).measurable.sub h.measurable

include hL in
lemma int_fee : IntegrableOn (fun b => L (r.cell hc b)) I := by
  have h : Antitone fun b => rk (r.cell hc b) := fun _ _ e ↦ rk_mono (r.antitone_cell hc e)
  rw [show (fun b => L (r.cell hc b)) = (fun b => L (r.cell hc b) + rk (r.cell hc b)) -
    fun b => rk (r.cell hc b) by ext; simp]
  exact (((r.anti hc L hL).antitoneOn I).integrableOn_isCompact isCompact_Icc).sub
    ((h.antitoneOn I).integrableOn_isCompact (μ := volume) isCompact_Icc)


private lemma update {Z} (q : Round f u Z) (p d : ℝ → ℝ)
    (hq : ∀ g, q.F g = p (r.F g)) (hp : StrictMonoOn p I)
    (h0 : p 0 = 0) (h1 : p 1 = 1) (hd : ∀ x, HasDerivAt p (d x) x) :
    q.area hc L = ∫ b in I, L (r.cell hc b) * d b := by
  have h : p '' I = I := by
    have hcont : ContinuousOn p I := fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    rw [hcont.image_Icc_of_monotoneOn zero_le_one hp.monotoneOn, h0, h1]
  have hu := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc
    (fun x _ ↦ (hd x).hasDerivWithinAt) hp.monotoneOn (fun b ↦ L (q.cell hc b))
  rw [h] at hu
  refine hu.trans (setIntegral_congr_fun measurableSet_Icc ?_)
  intro b hb
  have : q.cell hc (p b) = r.cell hc b := by
    apply f.injective
    rw [q.recover_cell, r.recover_cell]
    congr 1
    ext g
    simp only [mem_ofPred, hq, hp.lt_iff_lt hb (r.bounds _)]
  simp [this, mul_comm]

include hL in
lemma area_update : r.lo.area hc L + r.hi.area hc L = 2 * r.area hc L := by
  rw [r.update hc L r.lo (fun x => x^2) (fun x => 2*x) r.lo_F ?_ (by norm_num) (by norm_num) ?_,
    r.update hc L r.hi (fun x => 2*x - x^2) (fun x => 2 - 2*x) r.hi_F ?_
      (by norm_num) (by norm_num) ?_]
  · rw [← integral_add, area, ← integral_const_mul]
    · congr 1; ext; ring
    · exact (r.int_fee hc L hL).mul_continuousOn (by fun_prop) isCompact_Icc
    · exact (r.int_fee hc L hL).mul_continuousOn (by fun_prop) isCompact_Icc
  · intro x _ y hy h; nlinarith [hy.2]
  · intro x; simpa using! ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_id' x).pow 2)
  · intro x hx y _ h; nlinarith [hx.1]
  · intro x; simpa using! (hasDerivAt_id' x).pow 2

end Round

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
