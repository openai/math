module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Avatar
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Scalar.Pivot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Signal.Enlarge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Existence of generic evaluation; bootstrapping to stable stage
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open _root_.CategoryTheory
open ED ArithmeticIntersections Forms
open Arith (Signal)

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]

variable [Division.Laws] [PencilExtension.{0}] [Uncountable B.k]
variable {L : T.Level} [Signal.Prices L.scalarHom] [L.Outlook]

omit [Points B.k] [Points.FramesAPI B.k] in
public theorem portraits
    (hs : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a) :
    L.Portraits := by
  intro d _ D hD
  obtain ⟨g, A, ρ, p, he, hg, hr, -, hρ⟩ :=
    hD.portrait Outlook.valid L.scalarHom hs
  let X : L.H.Bundle := D 0
  have rat : (X.meter L.scalarHom).Rational ρ :=
    fun a => (X.meter_rat (ρ a)).mpr (hρ a)
  obtain ⟨C, σ, f, eq, rat, inj, inv, -⟩ := Signal.enlargeAction rat
  refine ⟨g, C, p.map f.hom, σ, he, ?_, hr, ?_, ⟨hD.pos, rat⟩, inj, inv⟩
  · unfold Gauge.Based Gauge.lat
    rw [he]
    erw [Arith.Form.reframe_refl]
    simp
  · intro W V a
    rw [hg, ← eq]
    rfl

variable [Points.HeightAPI B.k]

public theorem stableStage_of
    (hs : ∀ a, L.H.kEnd (L.scalarHom (algebraMap K0 B.k a)) = L.hScalar a)
    (hc : L.hScalar.Calibration L.scalarHom)
    {v : Arith.EchoFn L.scalarHom L.height}
    (ker : Arith.Echo v) (tr : L.vPull v) (ev : L.vEval v) :
    L.StableStage ∧ L.Avatar v := by
  have hp : L.Portraits := portraits hs
  suffices h : L.Avatar v from ⟨⟨hs, hp, hc, v, h⟩, h⟩
  refine ⟨ker, ?_, ?_, ?_, tr, ev⟩
  · intro w
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨d, _, D, a, u, hu, hd, -⟩ := Outlook.efficient w hε
    obtain ⟨g, A, p, ρ, -, base, -, read, hx, -, -⟩ := hp hu.horizontal
    exact ⟨u, ⟨A, _, hx, p.phi a, Subtype.ext <|
      (ev hu.horizontal hx ⟨g, base, read⟩ a).trans hu.vec⟩, hd⟩
  · intro A C x hx f
    exact ker.matches_eq (hx.comp f) hx
      ⟨.refl _, x.carrier.rat_aid, fun _ => by simp [Signal.hom_comp]⟩
  · intro A x hx X hr
    exact ⟨hx.left hr, ker.spect hx hr⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
