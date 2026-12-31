module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Shade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MapPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# A solo voice on any pose grid
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
open ArithmeticIntersections Arith ED
open scoped Ac

lemma map_dist {R : Arith} (f : R.AddMap R) {c} (hc : 0 ≤ c)
    (h : ∀ X, R.deg (f.c X) = c * R.deg X)
    {X : R.G} {U V : Form X} (e : edist U V < ⊤) :
    edist (f.form U) (f.form V) = ENNReal.ofReal c * edist U V := by
  have t {U V : Form X} (e : edist U V < ⊤) :
      (f.form U).pole (f.form V) (aid _) = ENNReal.ofReal c * U.pole V (aid _) := by
    simpa using f.pole_form (t := R.degLength) (ℓ := R.degLength) hc
      (fun X _ => h X) (Form.edist_lt_top.mp e)
  rw [Form.edist_eq, Form.edist_eq, t e, t ((edist_comm ..).trans_lt e), mul_add]


lemma push_dist {R : Arith} {C : Ac} {F : AF C R.B} (m : BasedAddMap F F)
    {c} (hc : 0 ≤ c) (h : ∀ X, R.deg (m.c X) = c * R.deg X)
    [Division] {d : Type} [Fintype d] {A : Diagram d R.B}
    {X : C} {g : Gauge A (F.bundle X)} (hg : g.Based) :
    edist ((g.push m).lat 0) (F.bundle X).form =
      ENNReal.ofReal c * edist (g.lat 0) (F.bundle X).form := by
  have e : (m.form (F.bundle X).form).reframe (m.giso X) = (F.bundle X).form := by
    rw [AddMap.form_bundle, Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
    exact ⟨⟨(m.ciso X).hom,rfl⟩, ⟨(m.ciso X).inv,rfl⟩⟩
  rw [Gauge.lat_push, ← map_dist _ hc h hg, ← Form.edist_reframe _ _ (m.giso X),e]

@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

variable [SecondCountableTopology T.K] [L.BenchKit] [L.Running]
open scoped BenchKit
open Wires.Denoms

variable {A : Diagram d L.H.B} (P : L.Plaque A) (i : Fin n)

def voice : Instrument n d P.spool where
  C := P.C
  frame := P.p
  act p := P.live.act (p i)
  atPose p := (Harness.mk A P.g).move (p i)


lemma voice_act_one (x) : (voice P i).act 1 x = P.act x := by
  apply KEnd.ext
  apply P.spool.send_injective P.spool
  change P.spool.send _ (P.spool.wind _ 1 (KEnd.hom (P.act x))) = _
  rw [send_wind]
  exact L.wires.score.tr_one ((P.spool.strict_send P.spool _).mpr (P.strictAct x)).rat

lemma voice_voice (h : Leveled A) :
    (voice P i).Voice i ⟨A,P.g⟩ where
  horizontal := P.horizontal
  leveled := h
  strict := P.strict
  harness _ := rfl
  act e := congrArg P.live.act e
  reads := by intro W V u; beta_reduce; rw [voice_act_one]; exact P.reads u
  strictAct := by intro x; rw [voice_act_one]; exact P.strictAct x

lemma voice_color : Color (voice P i).act := by
  intro x
  have e := (P.spool.strict_send P.spool _).mpr (P.strictAct x)
  change L.denoms.Background (context L n)
    (fun p => P.spool.send P.spool (P.spool.wind P.spool (p i) (KEnd.hom (P.act x))))
  simp_rw [send_wind]
  exact (Background.unary ((context L n).coord i) e).congr
    (fun p => by rw [Context.eval_coord]; rfl)

/-- The numeric scale of translation. -/
def RiseLaw (L : T.Level) : Prop :=
  ∀ z X, L.H.deg ((L.rise z).c X) = z.scale * L.H.deg X

variable [L.Outlook]

lemma voice_ready (h : RiseLaw L) : (troupe L n).Ready (voice P i) := by
  have g := P.live_good
  refine ⟨⟨g.pos,fun p => g.hor (p i),fun p => g.reads (p i),?_⟩,voice_color P i⟩
  have fin := P.strict.based
  refine ⟨(edist (P.g.lat 0) (L.wire P.tag).form).toReal,fun p => ?_⟩
  refine (push_dist (X := show B.R.N from P.tag) (L.rise (p i)) (p i).scale_pos.le
    (h _) fin).trans_le ?_
  have le : (p i).scale ≤ ratio p :=
    Finset.single_le_sum (f := fun i => (p i).scale)
      (fun j _ => (p j).scale_pos.le) (Finset.mem_univ i)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin.ne, mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal le) bot_le

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
