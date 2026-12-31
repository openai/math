module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Double
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Wing
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI

/-!
# Rank recovery; agreement of intercepts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Topology Filter

/-- Cost of a stamp in the transversal direction. -/
def rust (x : r.Pan X) (w : NNReal) : EReal := -T.d r.x (r.stamp w x)

/-- Affine regime and its intercept. -/
def Painted (x : r.Pan X) (p : Profile T.K) (a : ℝ) (b : EReal) : Prop :=
  ∀ w : NNReal, p.mass < w → r.rust x w = b + ↑((w:ℝ)*a : ℝ)

omit [A.Valid] in
theorem x_eq {i} (h : r.y ≠ i) : r.x = i := by
  revert h
  have k := r.ne
  revert k
  cases r.x <;> cases r.y <;> cases i <;> decide

variable [A.Unit] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [GammaAPI] [ActiveAPI]
  [r.e.Valid] [r.M.R.Coherent]

theorem sec_deficit_le (d : (duo T).pred X) (w : NNReal) :
    (↑((w:ℝ)*rk d - rk (r.sec w d) : ℝ) : EReal) ≤ -T.d r.y d := by
  have h := (r.M.bundle X).degree.le_capacity_sub (r.M.cut d) w
  rw [← r.rk_sec, r.rk_pred] at h
  rw [← r.e.d_cut]
  exact le_trans (by rw [← EReal.coe_neg, neg_sub]) (EReal.neg_le_neg_iff.mpr h)

theorem tendsto_sec_deficit (d : (duo T).pred X) :
    Tendsto (fun w : NNReal => (↑((w:ℝ)*rk d - rk (r.sec w d) : ℝ) : EReal))
      atTop (𝓝 (-T.d r.y d)) := by
  have h := ((r.M.bundle X).degree.tendsto_capacity_sub (r.M.cut d)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  rw [← r.e.d_cut]
  refine h.neg.congr (fun w => ?_)
  rw [Function.comp_apply, ← r.rk_sec, r.rk_pred, ← EReal.coe_neg, neg_sub]
  rfl

variable {r} {s : Reed A} [s.e.Valid] [s.M.R.Coherent]
  [T.ProductLaws] [LevelSourceAPI] [HaveDiagLength]
  [r.Stamped] [r.M.R.IsDense] [r.M.R.FormComplete]
  [s.Stamped] [s.M.R.IsDense] [s.M.R.FormComplete]
  [(drain A).NeBot] [r.Leak s] [s.Leak r]
  {x : r.Pan X} {y : s.Pan X} {q G p} {a b : EReal}

private theorem paint_le (ne : r.y ≠ s.y) (h : r.Paired s q G p x y)
    (hx : r.Painted x p y.colen a)
    (hy : s.Painted y (r.turn s p) x.colen b) : a ≤ b := by
  obtain ⟨w,hw⟩ := ((NNReal.tendsto_coe_atTop.mpr tendsto_id)
    |>.eventually (eventually_gt_atTop p.mass)).exists
  change p.mass < (w : ℝ) at hw
  rw [← (EReal.addLECancellable_coe ((w:ℝ)*y.colen)).add_le_add_iff_right,
    ← hx w hw, rust, r.x_eq ne]
  apply le_of_tendsto (s.tendsto_sec_deficit (r.stamp w x))
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
      (eventually_gt_atTop (r.turn s p).mass)] with v hv
  change (r.turn s p).mass < (v : ℝ) at hv
  rw [← (EReal.addLECancellable_coe ((v:ℝ)*x.colen)).add_le_add_iff_right,
    add_right_comm b, ← hy v hv, rust, s.x_eq ne.symm]
  refine le_trans ?_ (add_le_add_left (r.sec_deficit_le (s.stamp v y) w) _)
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← twinRank, ← twinRank, r.twin_eq s ne h hw hv,
    r.stamped.rank hw.le h.fits, s.stamped.rank hv.le h.symm.fits]
  exact le_of_eq (by ring)

theorem paint_eq (ne : r.y ≠ s.y) (h : r.Paired s q G p x y)
    (hx : r.Painted x p y.colen a)
    (hy : s.Painted y (r.turn s p) x.colen b) : a = b := by
  refine (paint_le ne h hx hy).antisymm (paint_le ne.symm h.symm hy ?_)
  rwa [turn_turn]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
