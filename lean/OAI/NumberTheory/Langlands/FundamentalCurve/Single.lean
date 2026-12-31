module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Eval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic

/-! # Game unary stack laws -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

open CategoryTheory Sites Filter TimeGroup

section
variable [ContinuousConstSMul G.Z G.Pt] (a : Pattern G.Pt)

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.turn_mul (z w : G.Z) :
    a.turn (z * w) = (a.turn z).turn w := by
  refine Pattern.ext' (Set.ext fun _ => ?_) (fun _ => ?_)
  · simp only [Pattern.mem_carrier_turn, mul_smul]
  · simp only [Pattern.turn_apply, scale_mul, mul_smul]
    rw [mul_comm (scale z),mul_assoc]

theorem _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.turn_one : a.turn 1 = a :=
  Pattern.ext' (Set.ext fun _ => by simp) (fun _ => by simp)

end

namespace OperatorRules

variable (h : g.OperatorRules s)
include h

theorem read_single (x : g.Chart C₁) (z : G.Z) :
    g.read (fun _ => z) x = s.tr z (g.read 1 x) :=
  h.single_stage.read_pose x z

variable [s.Play g.model]

theorem unit_read_single (x : g.Chart C₁) (hx : IsUnit (g.read 1 x)) (p) :
    IsUnit (g.read p x) := by
  obtain ⟨z,rfl⟩ := h.single_stage.pose_bijective.2 p
  rw [h.read_single, ← s.rank_eq_one, s.rank_tr z (h.strict x _).rat]
  exact s.rank_eq_one.mpr hx

theorem regular_single (x : g.Chart C₁) (hx : IsUnit (g.read 1 x))
    {c} {u : c ⟶ C₁} (r : g.Plan u) : IsRegular (g.map r x) := by
  have hr (p) : IsUnit (g.read p (g.map r x)) :=
    by rw [Game.read_map]; exact (h.unit_read_single _ hx _).map _
  constructor
  · intro a b e
    dsimp only at e
    exact Shadow.Stage.Chart.ext fun p => (hr p).mul_left_cancel (by rw [← map_mul,← map_mul,e])
  · intro a b e
    dsimp only at e
    exact Shadow.Stage.Chart.ext fun p => (hr p).mul_right_cancel (by rw [← map_mul,← map_mul,e])

variable [A.Top]

theorem depth_read_single (x : g.Chart C₁)
    {c} {u : c ⟶ C₁} (r : g.Plan u) (p) {z} (hz : u.act p = fun _ => z) (q : G.Pt) :
    s.depth (A.inc q) (g.read p (g.map r x)) =
      scale z * s.depth (A.inc (z • q)) (g.read 1 x) := by
  rw [Game.read_map,(s.pres_move _).depth _ (h.strict x _).rat,hz,
    h.read_single,s.depth_tr _ _ (h.strict x _).rat,A.inc_smul]

variable [G.Top] [s.Gates g.model]

theorem single_on (a) :
    ((g.single s).ord a).on (g.origin C₁) = (g.stage C₁).unaryIdeal 1 s a :=
  h.single_localizes.umarks_on _

theorem single_regular {c} (u : c ⟶ C₁) :
    (g.single s).Regular ((g.diagram.map u).obj (g.origin c)) := by
  intro a
  obtain ⟨_,_,e,_,x,hx⟩ := h.single_localizes.gate_avoid a isOpen_univ (Set.subset_univ _)
  rw [g.origin_eval _ (g.plan u), h.single_on]
  exact ⟨_, Ideal.mem_map_of_mem _ (Shadow.Stage.pass_mem (hx.pass e)),
    h.regular_single _ hx.isUnit_read _⟩

private theorem turn_le (a) (z : G.Z) :
    ((g.single s).ord a).restrict (g.diagram.map (Context.shift C₁ z)) ≤
      (g.single s).ord (a.turn z) := by
  let u := Context.shift C₁ z
  have hz : u.act 1 = fun _ => z := funext fun _ => mul_one z
  apply h.single_localizes.umarks_chart.le_iff.mpr
  rw [Display.Eqn.restrict_on,g.origin_eval _ (g.plan u),h.single_on,h.single_on]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  refine Shadow.Stage.pass_mem (fun q hq => ?_)
  obtain ⟨t,ht,e⟩ := h.single_localizes.mem_unaryIdeal.mp hx (z • q) hq
  have hp := scale_pos z
  refine ⟨scale z * t, mul_lt_mul_of_pos_left ht hp, ?_⟩
  filter_upwards [(continuous_const_smul z).continuousAt.eventually e] with y hy
  change _ ≤ s.depth (A.inc y) (g.read 1 (g.map _ x))
  rw [h.depth_read_single x _ 1 hz, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr hp.le)

theorem singleRules : g.SingleRules s where
  single := h.single_localizes.umarks_fracs
  single_chart := h.single_localizes.umarks_chart
  single_on := h.single_on
  single_turn a z := by
    apply le_antisymm (h.turn_le a z)
    have p := Display.Eqn.restrict_mono (h.turn_le (a.turn z) z⁻¹)
      (g.diagram.map (Context.shift C₁ z))
    rwa [← Pattern.turn_mul,mul_inv_cancel,Pattern.turn_one,← Pseudo.eqn_comp,
      ← Context.shift_mul, inv_mul_cancel, Context.shift_one, Pseudo.eqn_id] at p
  single_regular := h.single_regular

end OperatorRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
