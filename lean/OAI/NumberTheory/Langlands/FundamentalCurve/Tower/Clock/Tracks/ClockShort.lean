module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClockTracks
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Tangents.TangentUniform
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadLights
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.TrialContinuity
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # Calendar: continuity and short duration -/

public noncomputable section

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

namespace Clock.Tracks
variable {c : T.Clock J} (h : c.Tracks y i)
include h

theorem cont {V : B.R.N → Type} {L : Type} (t : PPTrial V L X)
    {D : Type} [TopologicalSpace D]
    (z : D → T.Z) (s : D → ℝ) (x : D → ∀ {Y}, V Y → (T.prod J).pred Y)
    (a : D → L → ℝ) (hz : Continuous z) (hs : Continuous s)
    (hx : ∀ ⦃Y⦄ (k : V Y), Continuous fun d => x d k) (ha : ∀ k, Continuous fun d => a d k) :
    Continuous (fun d => (c.read (z d) (s d)).val t (x d) (a d)) := by
  obtain ⟨P,ζ,ea⟩ := Port.exists_point T h.hi 1
  let x' d {Y} (k : V Y) := T.actAt i (z d)⁻¹ (x d k)
  have hu : Continuous (fun d => (P.read ζ (s d)).val t (x' d) (a d)) := by
    simp only [Port.read, Realization.evalRead, chamber_val]
    apply Place.Eval.continuous_trialLen _ _ _ continuous_const hs _ ha
    intro Y k
    have ct : (T.actionAt i).IsContinuous := fun _ p => T.continuous_actAt _ p
    exact P.e.emb.isometry.continuous.comp (ct.continuous_apply hz.inv (hx k))
  apply hu.congr
  intro d
  rw [← h.same P ζ, ea]
  simpa only [one_mul, mul_inv_cancel] using
    (h.warp_i (z d) (z d)⁻¹).val (s d) t (x d) (a d)

theorem tangents : Tangents c.read (T.const y) c.res where
  atPt := h.tangent
  cont d _ u v := by
    have k {X} (t : PPTrial (T.prod J).pred ℝ X) :
        Continuous (fun z => (c.read z d).val t id id) :=
      h.cont t _ _ _ _ continuous_id' continuous_const
        (fun _ _ => continuous_const) (fun _ => continuous_const)
    simp only [dist_eq_rdist, rdist_eq]
    exact (k (.sup (.cut u) (.cut v))).sub (k (.inf (.cut u) (.cut v)))
  mono z _ u v a b _ hab := by
    obtain ⟨P,ζ,rfl⟩ := Port.exists_point T h.hi z
    rw [Same.dist_sp (h.same P ζ a), Same.dist_sp (h.same P ζ b)]
    apply chamber_dist_mono _ _ _ _ _ hab

theorem res_dist_le (z : T.Z) (u v : (T.prod J).pred X) {d : ℝ} (hd : 0 < d) :
    dist (c.res z u) (c.res z v) ≤
      dist ((c.read z d).sp u) ((c.read z d).sp v) / d := by
  let term : PPTerm (T.prod J).pred X := .sup (.var u) (.var v)
  let term' : PPTerm (T.prod J).pred X := .inf (.var u) (.var v)
  rw [dist_eq_rdist, rdist_eq]
  refine le_of_tendsto (((h.tangent z).term_rk term id).sub ((h.tangent z).term_rk term' id)) ?_
  filter_upwards [Ioc_mem_nhdsGT hd] with e he
  rw [← sub_div]
  refine le_trans ?_ (h.tangents.mono z u v he.1 he.2)
  rw [dist_eq_rdist, rdist_eq]
  exact le_rfl

theorem lights (z s) : (c.read z s).Lights (T.axis y).range := by
  have g := (h.line z).good s
  refine g.lights ?_
  rintro X _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
  refine le_antisymm (g.dist_sp ..) ?_
  rcases le_or_gt s 0 with hs|hs
  · rw [max_eq_right hs, zero_mul]; exact dist_nonneg
  have le := h.res_dist_le z (T.axis y u) (T.axis y v) hs
  rw [h.res_axis, h.res_axis, Emb.dist_app, Emb.dist_app] at le
  rw [max_eq_left hs.le, Emb.dist_app]
  exact (le_div_iff₀' hs).mp le

end Clock.Tracks
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
