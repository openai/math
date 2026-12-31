module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Survey
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # Short-distance matching at a port. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

namespace Port
open JetLaw

variable (P : T.Port y i) (ζ : P.Pt) (γ : ReturnGerm B.P)

private theorem range (s : ℝ) (x : T.unary.pred X) :
    let z := P.addr ζ
    let f w := T.sample.act (B.R.ofN X) w (T.D.sub.incl x)
    dist ((P.read ζ s).sp (T.axis i (T.D.action.act z x)))
        ((P.read ζ s).sp (T.axis y x)) =
      γ.distance (B.R.ofN X) (s * scale z) (fun _ => f z)
        (fun n => f (z * (γ.theta T.sample)⁻¹ * tauBack n)) / scale z := by
  intro z f
  let g n := f (z * (γ.theta T.sample)⁻¹ * tauBack n)
  have eq w : f w = T.D.sub.incl (T.D.action.act w x) :=
    ((Level.full (T := T)).eval_eq_act ..).symm.trans (T.D.eval_incl ..)
  let p : Grid Unit Unit → Probe (B.R.ofN X)
    | .row _ => .cut fun _ => f z
    | .col _ => .cut g
    | .mark a => .mark (max a 0 * scale z)
  let h (_ : Unit) := T.D.action.act z x
  let v (_ : Unit) := x
  have col (t) :
      (P.read ζ s).voids 1 t (fun a => T.axis i (h a)) (fun a => T.axis y (v a)) =
        colen γ (s * scale z) t p / scale z := by
    rw [P.exact_grid (unary_levelled γ) (T.unary_beamLaw γ i) _ (fun _ => T.axis_const P.hi.symm _)]
    apply Tendsto.limUnder_eq
    let k n a := T.D.action.act (z * ((γ.theta T.sample)⁻¹ * tauBack n)) (v a)
    apply tendsto_colen γ (F := B.R.nInclT) T.D.sub.incl s (scale_pos z) h k t p
    · exact fun _ => congrArg Probe.cut (funext fun _ => eq z)
    · exact fun _ => congrArg Probe.cut (funext fun n =>
        (congrArg f (mul_assoc ..)).trans (eq _))
    · exact fun _ => ⟨_,rfl,max_eq_left (mul_nonneg (le_max_right ..) (scale_pos z).le)⟩
  rw [γ.distance_eq]
  have e := congrArg₂ (· - ·)
    (col (.inf (.leaf (.row ())) (.leaf (.col ()))))
    (col (.sup (.leaf (.row ())) (.leaf (.col ()))))
  simp only [voids, colen, gap, top_inf_eq, div_one, ← sub_div, sub_sub_sub_cancel_left] at e
  rw [dist_eq_rdist, rdist_eq, dist_eq_rdist, rdist_eq]
  exact e

public theorem matches_axis (x : T.unary.pred X) :
    Matches (P.read ζ) (T.axis y x) (T.axis i (T.D.action.act (P.addr ζ) x)) := by
  obtain ⟨γ,hγ⟩ := T.exists_return
  rw [Matches, Metric.tendsto_nhds]
  intro ε hε
  have hx : T.sample.Core (B.R.ofN X) (T.D.sub.incl x) :=
    Level.IsTape.wire_core (L := Level.full (T := T)) x
  obtain ⟨c,hc,k⟩ := hx.family.matching _ (half_pos hε)
  let z := P.addr ζ
  filter_upwards [Ioc_mem_nhdsGT hc] with s hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg hs.1.le), dist_comm,
      P.range ζ γ, div_div]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact (div_le_iff₀ (mul_pos (scale_pos z) hs.1)).mpr
    ((k z γ hγ (mul_pos hs.1 (scale_pos z))
      (mul_le_mul_of_nonneg_right hs.2 (scale_pos z).le)).trans (le_of_eq (by ac_rfl)))

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
