module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Show.Soundtrack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Detecting on the wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith ED
open scoped Ac

section

variable [Division] {d : Type} [Fintype d]
    {R S : Arith} {D : Diagram d R.B}

lemma ClearGain.based {X : R.Bundle} {g : ED.Gauge D X} (h : ClearGain g) : g.Based :=
  ((Form.pole_hom_finite ..).mp
    ((Bundle.rat_iff_finite_form_pole ..).mp
      (Bundle.Rat.inv (e := (g.e 0).symm) (h 0))))

lemma ClearGain.push {C : Ac} {F : AF C R.B} {G : AF C S.B}
    {X : C} {g : ED.Gauge D (F.bundle X)}
    (h : ClearGain g) (m : BasedAddMap F G) :
    ClearGain (g.push m) :=
  fun W => (Bundle.rat_map (G.bundle X) (m.bundle (F.bundle X)) (m.ciso X).inv).seq
    (m.rat (h W))

end

open Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open scoped InnerProductSpace

namespace Show
variable {T} [Division] [Algebra K0 B.k]
  {s : Stair T} {S : Cof} {y : T.high.height}
  {d : Type} [Fintype d] {D : Diagram d T.low.H.B}
  (U : Show s S y D)
variable [T.low.Running]

open Forms

variable [Division.Laws] [PencilExtension.{0}] [T.high.Outlook] [B.R.Coherent]

abbrev board := CommAlgCat.of B.k (U.b.B × U.b.B)

lemma seat :
    T.high.engine.Read (B := U.board) B.heightScalar (T.high.realDiagram U.scene)
      (twinFrame U.b.x) U.track where
  horizontal := Level.Outlook.realize U.scene_hit.1
  pos := T.high.wires.word_pos U.w
  rat := U.rat_track
  presents := by
    obtain ⟨g,c,r⟩ := U.reads
    let X := U.w.baseObj
    let m := (T.high.horiz false).realize.toBasedAddMap
    let v : ED.Gauge (T.high.realDiagram U.scene) (B.R.ofNG X) :=
      g.push (X := (show B.R.N from X)) m
    have k : ClearGain v := c.push (X := (show B.R.N from X)) m
    refine ⟨⟨v.e⟩, ?_, ?_⟩
    · change edist (v.lat 0) (B.R.ofNG X).form.rep.form < ⊤
      simpa [ED.Gauge.Based] using k.based
    · intro W V a
      refine (g.op_push (X := (show B.R.N from X)) m a).trans ?_
      beta_reduce
      erw [r,U.hom_track]
      rfl

variable [Points B.k] [Points.FramesAPI B.k] [T.high.HasToSt]

lemma audible :
    ⟪T.high.toSt y, T.high.frame.vWire (R := U.board)
      (T.high.score.meter B.k) _ U.track ((twinFrame U.b.x).phi U.m.x)⟫_ℂ ≠ 0 := by
  obtain ⟨_,v,e,h⟩ := U.scene_hit
  rw [← T.high.engine_toSt.read U.seat]
  unfold snaps at e
  rw [e]
  exact (T.high.toSt_inner y v).trans_ne h

end Show
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
