module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Avatar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ED.Gauge.Spectator
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FramePositive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Reframe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Comparing an operator echo with family vectors

Verify evaluation compatibility for a proposed stable stage echo on signals.
It suffices to know its value on horizontal wires.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve
open scoped Ac

namespace ED.Gauge

variable [Division] {R S : Arith} {d : Type} [Fintype d]
variable {A : Diagram d R.B} {X : R.Bundle} {g : Gauge A X}

lemma based_iff_rat : g.Based ↔ Arith.Bundle.Rat (A 0) X (g.e 0).hom :=
  ((Arith.Form.pole_hom_finite ..).symm).trans (Arith.Bundle.rat_iff_finite_form_pole ..).symm

lemma Based.rebase (hg : g.Based) {Y i} (hi : X.Rat Y (IsoA.hom i)) :
    (g.rebase Y i).Based :=
  based_iff_rat.mpr ((based_iff_rat.mp hg).seq hi)

variable {C : Ac} {F : AF C R.B} {G : AF C S.B}

lemma Based.push {X : C} {g : Gauge A (F.bundle X)} (hg : g.Based)
    (m : Arith.BasedAddMap F G) : (g.push m).Based :=
  Based.rebase (based_iff_rat.mpr <| m.toAddMap.rat (based_iff_rat.mp hg))
    (Arith.Bundle.strictIso_mapIso (m.bundle (F.bundle X)) (G.bundle X) (m.ciso X)).hom.rat

end ED.Gauge

namespace FundamentalCurve.Tower.Level
open _root_.CategoryTheory
open ED ArithmeticIntersections Forms
open ArithmeticIntersections.Arith (Signal)

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]

variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores] [L.Running]

/-- Behavior on wires. -/
@[expose] public def vViz (v : Arith.EchoFn L.scalarHom L.height) : Prop :=
  ∀ {X : B.R.NG} {A : CommAlgCat.{0} B.k} (ρ : A →ₐ[B.k] L.wireEnd X),
    let x : Signal L.scalarHom A := ⟨L.wire X, ρ⟩
    x.Good → ∀ p, L.toSt (v x p) =
      L.frame.vWire (L.score.meter B.k) X ((L.liftEnd X).comp ρ) p

variable {L} [L.Outlook] [L.HasToSt]
variable {v : Arith.EchoFn L.scalarHom L.height}

lemma vViz.eval (hv : L.vViz v)
    {X : B.R.NG} {A : CommAlgCat.{0} B.k} (ρ : A →ₐ[B.k] L.wireEnd X)
    {d : Type} [Fintype d] {D} (hD : L.hScalar.Horizontal (d := d) D)
    {p : Framed B.k d A} :
    let x : Signal L.scalarHom A := ⟨L.wire X, ρ⟩
    x.Good → Presents D (L.wire X) p x.hom →
      ∀ u, (v x (p.phi u)).val =
        B.heightScalar.vec (L.realDiagram D) (GaussRat.toComplex ∘ u) := by
  intro x hx hp u
  have read : L.engine.Read B.heightScalar (L.realDiagram D) p
      ((L.liftEnd X).comp ρ) := by
    refine ⟨Outlook.realize hD, fun b => (L.rat_liftEnd _).mpr (hx.rational b),
      (L.size_wire X).symm ▸ hx.pos, ?_⟩
    obtain ⟨g, hb, hg⟩ := hp
    let Y : B.R.N := X
    let m := (L.horiz false).realize
    let r : Gauge (L.realDiagram D) (B.R.ofNG X) := g.push (X := Y) m.toBasedAddMap
    have hr : r.Based := hb.push (X := Y) m.toBasedAddMap
    refine ⟨⟨r.e⟩, ?_, ?_⟩
    · change edist (r.lat 0) (B.R.ofNG X).form.rep.form < ⊤
      simpa [Gauge.Based] using hr
    · intro W V a
      refine (g.op_push (X := Y) m.toBasedAddMap a).trans <| congrArg B.R.ng.map ?_
      exact (congrArg L.liftArrow (hg a)).trans (L.hom_liftEnd _).symm
  have sees := read.sees u
  have hs := HasToSt.engine_toSt (L := L)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← hs.norm_eq, map_sub, sees.toSt hs]
  · rw [← hv ρ hx]
    exact norm_eq_zero.mpr (sub_self _)
  · exact (L.engine.visible _).sub_mem
      (HasToSt.echoes.le_visible (v x (p.phi u)).property)
      (L.engine.visible_mem _ sees.visible)

variable (L) in
/-- After spectator and compression, same echo vector, and any gauge reading
on a horizontal family now has one too on that family with spectator. -/
@[expose] public def vFit (v : Arith.EchoFn L.scalarHom L.height) : Prop :=
  ∀ {A : CommAlgCat.{0} B.k} {x : Signal L.scalarHom A}, x.Good →
    ∃ (Z S : B.R.NG), ∃ i,
    let U := x.carrier.tensor (L.wire S)
    let y := (x.left (L.wire S)).replace (L.wire Z) i
    (L.wire S).rank = 1 ∧ U.StrictIso (L.wire Z) i ∧ y.Good ∧
    (∀ p, v x p = v y p) ∧
    ∀ {d : Type} [Fintype d] {D} (_ : L.hScalar.Horizontal (d := d) D)
        {p : Framed B.k d A} (g : Gauge D x.carrier), g.Based → g.Reads p x.hom →
      let D' := D.post (tRight (L.wire S).inB)
      L.hScalar.Horizontal D' ∧ ∃ g' : Gauge D' y.carrier, g'.Based ∧ g'.Reads p y.hom ∧
      ∀ W, Arith.Bundle.Rat (D W) x.carrier (g.e W).hom →
        Arith.Bundle.Rat (D' W) y.carrier (g'.e W).hom

variable (L) in
@[expose] public def Showcase : Prop :=
  L.StableStage ∧ ∃ v, L.Avatar v ∧ L.vViz v ∧ L.vFit v

variable [Points.HeightAPI B.k] [Signal.Prices L.scalarHom] [L.Stock] in
omit [Points.FramesAPI B.k] [SecondCountableTopology T.K] [L.CoreScores]
  [L.Running] [L.HasToSt] in
public theorem vFit_of_echo (ker : Arith.Echo v) : L.vFit v := by
  intro A x hx
  obtain ⟨X, hX⟩ := Stock.any_rank (L := L) x.rank hx.pos.le
  obtain ⟨S, hS, i, hi⟩ := Stock.fit_wire x.carrier X hX.symm
  have pos : 0 < (L.wire S).rank := hS.symm ▸ zero_lt_one
  let y := (x.left (L.wire S)).replace _ i
  have hy : y.Good := (hx.left pos).replace _ _ hi.hom.rat
  refine ⟨_, _, _, hS, hi, hy, ?_, ?_⟩
  · intro p
    rw [← ker.spect hx pos, ← ker.change_eq (hx.left pos) _ _ hi.hom.rat]
  intro d _ D hD p g hb hg
  refine ⟨hD.spect Outlook.valid pos, _, (hb.spect _).rebase hi.hom.rat, ?_, ?_⟩
  · intro W V a
    rw [Gauge.op_rebase, Gauge.op_spect, hg]
    rfl
  · intro W hw
    exact (hw.wr _).seq hi.hom.rat

variable [Division.Laws] [PencilExtension.{0}] [B.R.Coherent] in
public theorem vViz.vEval (hv : L.vViz v) (fit : L.vFit v) : L.vEval v := by
  intro d _ D hD A x hx p hp u
  obtain ⟨g, hb, hg⟩ := hp
  obtain ⟨Z, S, i, hS, -, hy, eq, read⟩ := fit hx
  have pos : 0 < (L.wire S).rank := hS.symm ▸ zero_lt_one
  rw [eq, ← L.spect_real (Outlook.ambient_valid L) hD (Z := L.wire S) pos]
  obtain ⟨hD', g', hb', hg', -⟩ := read hD g hb hg
  exact hv.eval _ hD' hy ⟨g', hb', hg'⟩ u

end FundamentalCurve.Tower.Level
end OAI.NumberTheory.Langlands
