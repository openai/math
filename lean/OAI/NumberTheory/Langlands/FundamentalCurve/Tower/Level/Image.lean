module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
public import OAI.NumberTheory.Langlands.ED.StrictGauge
import OAI.NumberTheory.Langlands.StrictTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictPost
import OAI.NumberTheory.Langlands.FundamentalCurve.StablePull

/-!
# Horizontal gauge images
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED Forms

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores] [L.Outlook]
variable {d : Type} [Fintype d] {D : Diagram d L.H.B}
variable {X : B.R.NG} {g : Gauge D (L.wire X)}
variable {C : CommAlgCat.{0} B.k} {p : Framed B.k d C}
variable {ρ : C →ₐ[B.k] L.wires.End X}

omit [Points B.k] [Points.FramesAPI B.k] in
public theorem read_of_strict (hd : L.hScalar.Horizontal D)
    (hx : 0 < L.wires.size X) (hr : (L.wires.meter X).Rational ρ) (hg : g.Strict)
    (h : ∀ {U V} (a : Division.Arrow U V),
      L.liftArrow (g.op a) = KEnd.hom (ρ (p.eval a))) :
    L.engine.Read B.heightScalar (L.realDiagram D) p ρ where
  horizontal := Outlook.realize hd
  rat := hr
  pos := hx
  presents := by
    let m := (L.horiz false).realize
    let r : Gauge (L.realDiagram D) (B.R.ofNG X) :=
      g.push (X := (show B.R.N from X)) m.toBasedAddMap
    have hr : r.Strict := hg.push (X := (show B.R.N from X)) m.toBasedAddMap (fun h => m.toMap.strict h)
    refine ⟨⟨r.e⟩, ?_, ?_⟩
    · change edist (r.lat 0) (B.R.ofNG X).form.rep.form < ⊤
      simpa [Gauge.Based] using hr.based
    · intro U V a
      exact (g.op_push (X := (show B.R.N from X)) m.toBasedAddMap _).trans
        (congrArg B.R.ng.map (h a))

public theorem echo_of_strict {a : d → GaussRat} {v}
    (hd : L.Photo D (GaussRat.toComplex ∘ a) v)
    (hx : 0 < L.wires.size X) (hr : ∀ b, L.wires.Strict (KEnd.hom (ρ b))) (hg : g.Strict)
    (h : ∀ {U V} (f : Division.Arrow U V),
      L.liftArrow (g.op f) = KEnd.hom (ρ (p.eval f))) :
    L.Echo v ρ (p.phi a) := by
  have hρ : (L.wires.meter X).Rational ρ := fun b => (hr b).rat
  refine ⟨?_,hr,?_⟩
  · rw [← hd.vec]
    exact (L.read_of_strict hd.horizontal hx hρ hg h).sees a
  intro z
  refine ⟨_,fun b => (L.wires.hom_translate z hρ b).symm,?_⟩
  change L.engine.Sees B.heightScalar (L.hPull z v) _ _
  rw [← hd.tr]
  let m := L.D.translate false z
  let Y : B.R.N := X
  apply Wires.Engine.Read.sees _ a
  apply L.read_of_strict (Outlook.tr hd.horizontal z) hx (L.wires.translate_rat z hρ)
    (hg.push (X := Y) m.toBasedAddMap (fun hf => m.toTMap.strict (Outlook.rank_tr z) hf))
  intro U V f
  rw [g.op_push,L.wires.hom_translate,← h]
  exact (L.tr_liftArrow _ _).symm

public theorem echo_q_of_strict [L.Running]
    (hc : L.engine.Calibrated B.heightScalar)
    {σ : C →ₐ[B.k] L.wireEnd X} {a : d → GaussRat} {v}
    (hd : L.Photo D (GaussRat.toComplex ∘ a) v)
    (hx : 0 < L.wires.size X)
    (hσ : ∀ b, (L.wire X).Strict (L.wire X) (KEnd.hom (σ b)))
    (hg : g.Strict) (h : g.Reads p (fun b => KEnd.hom (σ b))) :
    let τ := (L.liftEnd X).comp σ
    L.Echo v τ (p.phi a) ∧
    (L.wires.meter X).q τ (p.phi a) =
      (gram D (GaussRat.toComplex ∘ a) (GaussRat.toComplex ∘ a)).re := by
  intro τ
  have hr : ∀ b, L.wires.Strict (KEnd.hom (τ b)) :=
    fun b => (L.strict_liftEnd _).mpr (hσ b)
  have he {U V} (f : Division.Arrow U V) :
      L.liftArrow (g.op f) = KEnd.hom (τ (p.eval f)) :=
    (congrArg L.liftArrow (h f)).trans (L.hom_liftEnd _).symm
  refine ⟨L.echo_of_strict hd hx hr hg he,?_⟩
  rw [← Outlook.gram_realize hd.horizontal]
  exact hc (L.read_of_strict hd.horizontal hx (fun b => (hr b).rat) hg he) a

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
