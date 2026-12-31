module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Price

/-!
# Threshold cost via continuous fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {C : Ac} [Tensor C] {S : WireSys C} {F : TFun C R.G}
  (g : S.EmbOver F R.wireSys)
  {X Y : C} {N : R.N} (q : Sq (R.ofN N).gen (F X))

open scoped ENNReal

def cost {Z : R.N} (x : R.wires.pred Z) := (- R.wireDeg x).toENNReal

variable [R.Coherent] (p : R.Pricing)

private def bill (n : ℕ) {Z : R.N} (x : R.wires.pred Z) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp n * (p.fees n).fee x)

private lemma tendsto_bill {Z : R.N} (x : R.wires.pred Z) :
    Tendsto (fun n => bill p n x) atTop (𝓝 (cost x)) := by
  have h := ((R.ofN Z).degree.tendsto_neg_levy x).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := (EReal.continuous_toENNReal.tendsto _).comp h.neg
  simpa [Function.comp_def] using! h'

private lemma bill_le (n : ℕ) {Z : R.N} (x : R.wires.pred Z) :
    bill p n x ≤ cost x := by
  have h := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr
    ((R.ofN Z).degree.le_neg_levy n x))
  simpa using! h

variable {T : WireSys C} [T.Independent] {f : S.Emb T}
  {G : Type*} [MeasurableSpace G] {u : T.Label X G}
  (r : Round f u Y) (hc : f.range.AttainClosed)

include p

private lemma measurable_bill (n : ℕ) :
    Measurable fun b ↦ bill p n (liftCell g q (r.cell hc b)) :=
  let B := priceBook g q (p.fees n)
  (measurable_const.mul (r.meas_fee hc B.L B.lip)).ennreal_ofReal

theorem measurable_cost :
    Measurable fun b ↦ cost (liftCell g q (r.cell hc b)) :=
  measurable_of_tendsto_metrizable (measurable_bill g q p r hc)
    (tendsto_pi_nhds.mpr fun _ ↦ tendsto_bill p _)

/-- Proposition `fc:C:threshold-cost`. See also `Round.recover_cell` for
the actual threshold cell's descent through the extension.

g realizes the category in ambient generic cuts; q the interval presentation
in the ambient neutral. r the experiment on X and Y (tag in an extension f;
hc automatic from attainment or for identity f). a identifies Y with an
ambient neutral M. -/
theorem threshold_cost (a : Auxiliary F Y) :
    ∫⁻ b in Icc (0 : ℝ) 1, cost (liftCell g q (r.cell hc b)) ≤
      cost (liftCut g q a r.cut) / ENNReal.ofReal (S.mass Y) := by
  conv_lhs =>
    arg 2
    ext b
    rw [← (tendsto_bill p _).liminf_eq]
  apply (lintegral_liminf_le (measurable_bill g q p r hc)).trans
  refine liminf_le_of_frequently_le ((Eventually.of_forall fun n => ?_).frequently)
  refine le_trans ?_ (ENNReal.div_le_div_right (bill_le p n _) _)
  let B := priceBook g q (p.fees n)
  unfold bill
  rw [← ofReal_integral_eq_lintegral_ofReal, ← ENNReal.ofReal_div_of_pos r.pos]
  · rw [integral_const_mul, mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Book.threshold (B := B) hc r a) (Real.exp_pos _).le)
  · exact (r.int_fee hc B.L B.lip).const_mul _
  · exact .of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le ((p.fees _).fee.nonneg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
