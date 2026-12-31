module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowAxisUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcCov
import OAI.NumberTheory.Langlands.Profile.ThinDivide
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Capsule
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Translate

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys


variable (A) (y : J)

theorem vertical_result : A.VerticalLaws y where
  toJetArc := A.vertical_valid y
  exact := (T.active y).vertical_exact A
  act_y hf _ x := (A.vertical_valid y).via_actAt hf x
  reindex g _ _ hf _ x := ((A.vertical_valid y).via_reindex g (A.vertical_valid _) hf x).symm
  act hf _ x _ hv := by
    simpa only [hv, Profile.right_one] using (A.vertical_valid y).via_act hf x hv
  thin {X} x ε hε := by
    obtain ⟨U,hU,c,hc,k⟩ := (T.active y).vertical_thin_piece A x hε
    refine ⟨c,hc, ?_⟩
    intro w a b hab hb low x' r clos
    have va := A.vertical_valid y
    let j := A.vertical y
    let cost := fun q : Profile T.K =>
      dist (j.gCut w a q x) (j.capsule w a q x')
    have fit {q} (h : q ≤ b) := (Profile.mass_le_mass h).trans hb
    refine Profile.divide_thin hab hU low
      (fun q => cost q ≤ A.tape.mult * (q-a).mass * (ε+r)) ?_ ?_ ?_
    · dsimp only [cost,j]
      rw [Arc.gCut, inf_eq_right.mpr ((va.ready (fit hab)).den_le_wCut x),
        Arc.capsule, sup_eq_right.mpr inf_le_right, dist_self,
        Profile.mass_sub_of_le le_rfl, sub_self,mul_zero,zero_mul]
    · intro q aq qb z hz t
      have close : dist (T.actAt y z x) x' ≤ r := by
        refine (isClosed_le ((T.continuous_actAt y x).dist continuous_const) continuous_const)
          |>.closure_subset_iff.mpr (fun u hu => clos u hu) <| hz
      have hq := fit qb
      refine (dist_triangle _ _ _).trans ((add_le_add (k aq hq z t)
        ((va.ready hq).dist_capsule_le (earlier_profile aq) _ _)).trans ?_)
      rw [va.mult, mul_add]
      apply add_le_add le_rfl
      change _ * (q.mass - a.mass) * _ ≤ _
      rw [← Profile.mass_sub_of_le aq]
      exact mul_le_mul_of_nonneg_left close
        (mul_nonneg A.tapeValid.mult_pos.le (q-a).mass_nonneg)
    · intro d e db eb m hd he
      have ad := m.ge.trans inf_le_left
      have ae := m.ge.trans inf_le_right
      have ade : a ≤ d ⊔ e := ad.trans le_sup_left
      have qf := fit (sup_le db eb)
      have join : j.den w a X ≤ j.den w d X ⊔ j.den w e X := by
        dsimp only [j,Arc.den]
        rw [← m, va.kernel, va.kernel, va.kernel, A.kernel_inf y w.property qf,
          TensorPP.lcyl_sup]
      have s : (d ⊔ e).mass = d.mass + e.mass - a.mass := by
        rw [← Profile.mass_sup_add_mass_inf, m,add_sub_cancel_right]
      refine ((va.ready qf).dist_split_le (earlier_profile ade) x x'
        (earlier_profile le_sup_left) (earlier_profile le_sup_right)
        (earlier_profile ad) (earlier_profile ae) join s).trans ?_
      refine (add_le_add hd he).trans (le_of_eq ?_)
      rw [Profile.mass_sub_of_le ad, Profile.mass_sub_of_le ae, Profile.mass_sub_of_le ade,s]
      ring

theorem axisUnary_result : A.AxisUnary y where
  kernel := A.axis_kernel_tape y
  sections w _ := A.axis_sections_tape y w
  jet hf _ x := (A.vertical_valid y).via_unary hf x

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable [ActiveWindowCore]

theorem HaveVertical.make : HaveVertical where
  verticalLaws A _ y := A.vertical_result y
  canSmooth T _ _ _ _ y X := T.smooth_exists y X

theorem HaveAxisUnary.make : HaveAxisUnary where
  toHaveVertical := HaveVertical.make
  toHaveUnaryTape := inferInstance
  axisUnary A _ y := A.axisUnary_result y

end OAI.NumberTheory.Langlands.FundamentalCurve
