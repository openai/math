module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.PageSlope

import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
Certificates: `hl.jet` is the jet by section exhaustion.
Also monotonicity of sections themselves by radix.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open ArithmeticIntersections Arith Filter TimeGroup
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

structure Corner : Prop where
  mult : hl.tapeArc.mult = t.mult
  ready {w} {f : Profile L.K} (h : f.mass ≤ (w:NNReal)) :
    hl.tapeArc.Ready (kappa L.K) w f
  kernel (w) (f) : hl.kernel w f = hl.tapeArc.kernel w f
  jet {X} (w) (f) (x : L.unary.pred X) :
    hl.jet w f x = hl.tapeArc.wCut w f x
  rad {p} (hp : p ∈ t.uses) {w u : NNReal} (h : w ≤ u)
      {f : Profile L.K} (hf : f.mass ≤ w) :
    hl.tapeArc.Transport (hl.rad p w u) f
  sections_rad {p} (hp : p ∈ t.uses) {w u} (h : w ≤ u)
      {X} (x : L.unary.pred X) :
    L.unary.map (X ◁ₐ hl.rad p w u) (hl.sections w x) ≤ hl.sections u x
  exhaust (f) {X} (x : L.unary.pred X) (hx : (B.R.ofN X).Rational (L.D.sub.incl x)) :
    Tendsto (fun w => dist (hl.jet w f x)
        (hl.sections w x ⊔ L.unary.ten.lcyl X (hl.kernel w f))) atTop (𝓝 0)
  le {w : NNReal} {f : Profile L.K} (hf : f.mass ≤ w) {X} (x : L.unary.pred X) :
    hl.sections w x ≤ hl.jet w f x

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
attribute [local implicit_reducible] NNReal.toReal

variable {X : B.R.N} {w u : NNReal}

private theorem push_sections {p} (hp : p ∈ t.uses) (h : w ≤ u)
    (x : L.unary.pred X) :
    L.unary.map (X ◁ₐ hl.rad p w u) (hl.sections w x) ≤ hl.sections u x := by
  rw [← L.D.sub.incl.app_le_app, inclMap, generic_left,
    hl.onWires.incl_sections, hl.onWires.incl_sections]
  have s := hl.source_good.sectionLaws
  refine (s.le_sections u.property (wire_core x)).mpr ?_
  refine (s.isSection w.property (wire_core x)).map
    hl.tape.mult_pos hl.tape.mult_pos _ 1 zero_lt_one
    (fun a b => by rw [one_mul]; exact Mor.gap_push ..) ?_
  refine .of_forall (fun f z => ?_)
  simp only [KernelSource.test, Sb.boxPlus, Mor.push_sup,
    ← Sb.top_tensor, ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push]
  refine sup_le_sup (Sb.tensor_mono le_rfl le_top) (Sb.tensor_mono le_top ?_)
  exact Mor.push_le_iff.mpr (hl.label.kernel_rad_pull hl.tape hp w.property h _).ge

theorem corner [OptimizationAPI] : hl.Corner where
  mult := rfl
  ready h := hl.tapeReady h
  kernel w f := (hl.tapeArc_kernel f w).symm
  jet w f x := (hl.tapeArc_wCut f w x).symm
  rad hp _ _ h f hf :=
    Ledger.transport hl.pages (by rw [hl.pages_eq]; exact hl.holds_page f)
      (by rw [hl.pages_eq]; exact hl.travels_page f hp) hf h
  sections_rad hp _ _ h _ x := hl.push_sections hp h x
  exhaust f _ _ hx := (hl.holds_page f).exhaust (hl.below hx)
  le hf _ x := (hl.holds_page _).sections_le hf x

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
