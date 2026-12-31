module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungRat
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActNearest
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.ArrowBasic

/-! # Wire motions on generic arrows -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

theorem tr_lift (z : L.Z) (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (s L).tr z (L.liftArrow f) = L.liftArrow ((L.D.translate false z).arrow f) := by
  change L.arrowTr .. = _
  rw [Tower.Level.arrowTr,L.down_liftArrow]


variable {L}

theorem tr_seq (z : L.Z) {g : Mor Y Z} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).tr z (f ≫ₐ g) = (s L).tr z f ≫ₐ (s L).tr z g := by
  obtain ⟨u,-,rfl⟩ := hf
  obtain ⟨v,-,rfl⟩ := hg
  erw [← L.liftArrow_seq,tr_lift,tr_lift,tr_lift,(L.D.translate false z).arrow_seq,
    L.liftArrow_seq]

theorem tr_tensor (z : L.Z) {V} {g : Mor Z V} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).tr z (f ⊗ₐ g) = (s L).tr z f ⊗ₐ (s L).tr z g := by
  obtain ⟨u,-,rfl⟩ := hf
  obtain ⟨v,-,rfl⟩ := hg
  rw [← L.liftArrow_tensor,tr_lift,tr_lift,tr_lift,L.wireTensor_natural,
    L.liftArrow_tensor]

theorem tr_add (z : L.Z) {g : Mor X Y} (hf : (s L).rat f) (hg : (s L).rat g) :
    (s L).tr z (f+g) = (s L).tr z f + (s L).tr z g := by
  obtain ⟨u,-,rfl⟩ := hf
  obtain ⟨v,-,rfl⟩ := hg
  have w := (L.D.translate false z).arrow_sub (u+v) v
  rw [add_sub_cancel_right,eq_sub_iff_add_eq] at w
  rw [← L.liftArrow_add,tr_lift,tr_lift,tr_lift,← w,L.liftArrow_add]

theorem rat_tr (z : L.Z) (hf : (s L).rat f) : (s L).rat ((s L).tr z f) := by
  obtain ⟨u,h,rfl⟩ := hf
  rw [tr_lift,rat_lift]
  exact (L.D.translate false z).rat_arrow u h

theorem tr_clear (z : L.Z) (hf : (s L).Clear f) : (s L).tr z f = f := by
  obtain ⟨i,h⟩ := (clear_iff ..).mp hf
  have h' := (L.liftArrow_map (U := X) (V := Y) i).trans (show _ = f from h)
  rw [← h',tr_lift]
  exact congrArg L.liftArrow ((L.D.translate false z).arrow_map i)

theorem tr_wr (z : L.Z) (hf : (s L).rat f) (Z : B.R.NG) :
    (s L).tr z (f ▷ₐ Z) = (s L).tr z f ▷ₐ Z := by
  rw [tr_tensor z hf (clear_id L Z).rat,tr_clear z (clear_id L Z)]

-- Translation via graphs.
private def sign (f : Mor X Y) : B.R.wires.pred (bip X Y) := (B.R.ng.map f).graph

private theorem dist_sign (L : T.Level) (f g : Mor X Y) :
    dist (sign f) (sign g) = 2 * (s L).rank (f - g) :=
  Mor.dist_graph (B.R.ng.map f) (B.R.ng.map g)

omit [SecondCountableTopology T.K] in
private theorem sign_inj : Function.Injective (sign (X := X) (Y := Y)) := by
  intro f g h
  suffices dist (B.R.ng.map f) (B.R.ng.map g) = 0 from B.R.faithful_ng (dist_eq_zero.mp this)
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [← Mor.dist_graph,mul_zero]
  exact dist_eq_zero.mpr h


private theorem sign_height (hf : (s L).rat f) :
    B.R.wireDeg (sign f) = ((-(s L).height f : ℝ) : EReal) := by
  rw [charge,neg_neg]
  exact (ambient hf).d_graph

private theorem sign_mem [ResolutionAPI false] (hf : (s L).rat f) : L.D.sub.mem (sign f) :=
  ((L.wireRat_iff _).mp hf).2

variable [T.WireTransition]

private theorem sign_tr (z : L.Z) (hf : (s L).rat f) :
    sign ((s L).tr z f) = L.D.eval z (sign f) :=
  L.arrowTr_graph hf z

theorem tr_mul (z w : L.Z) (hf : (s L).rat f) :
    (s L).tr (z * w) f = (s L).tr w ((s L).tr z f) := by
  apply sign_inj
  rw [sign_tr _ hf,sign_tr _ (rat_tr _ hf),sign_tr _ hf,L.D.eval_mul]


variable [ResolutionAPI false]

theorem tr_one (hf : (s L).rat f) : (s L).tr 1 f = f :=
  sign_inj ((sign_tr _ hf).trans (L.D.eval_one (sign_mem hf)))

theorem rank_tr (z : L.Z) (hf : (s L).rat f) :
    (s L).rank ((s L).tr z f) = (s L).rank f := by
  have k := clear_zero (X := X) (Y := Y) L
  have d := L.D.eval_dist_eq z (sign_mem hf) (sign_mem k.rat)
  rw [← sign_tr _ hf,← sign_tr _ k.rat,tr_clear z k,
    dist_sign L,dist_sign L,sub_zero,sub_zero] at d
  exact mul_left_cancel₀ (two_ne_zero' ℝ) d

theorem height_tr (h : L.D.ScalesDegree) (z : L.Z) (hf : (s L).rat f) :
    (s L).height ((s L).tr z f) = TimeGroup.scale z * (s L).height f := by
  have d := h z (sign_mem hf)
  rw [← sign_tr _ hf,sign_height (rat_tr _ hf),sign_height hf,← EReal.coe_mul,
    mul_neg,EReal.coe_eq_coe_iff,neg_inj] at d
  exact d

open Filter _root_.Topology

theorem tendsto_tr (h : L.D.IsContinuous) (hf : (s L).rat f) :
    Tendsto (fun z => (s L).rank ((s L).tr z f - f)) (𝓝 1) (𝓝 0) := by
  have g := tendsto_iff_dist_tendsto_zero.mp ((h.eval (sign f)).tendsto 1)
  simp only [← sign_tr _ hf,tr_one hf,dist_sign L] at g
  simpa using! g.div_const 2

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
