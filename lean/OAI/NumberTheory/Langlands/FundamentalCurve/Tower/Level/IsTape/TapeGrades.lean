module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.BaseAmbient

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]


open Jet (Port)

variable {a b : Profile L.K}

theorem incl_tapeArc_den (a : Profile L.K) (w X) :
    L.D.sub.incl (hl.tapeArc.den w a X) = Port.tape.D l w a (B.R.ofN X) := by
  rw [Arc.den, tapeArc_kernel]; exact hl.inclDen ..

theorem incl_gCut (hb : b.mass ≤ w) (x : L.unary.pred X) :
    L.D.sub.incl (hl.tapeArc.gCut w a b x) =
    Jet.layer l L.sample .tape w a b (B.R.ofN X) (L.D.sub.incl x) := by
  rw [Arc.gCut, tapeArc_wCut, L.D.sub.incl.app_inf, incl_tapeArc_den,
    hl.onWires.incl_jet hb]
  rfl

include hl in
omit [B.R.NeutralTensor] in
theorem layers (h : a ≤ b) (hb : b.mass ≤ w) :
    Jet.LayerLaws l L.sample .tape w a b :=
  hl.generic.layers h hb

section
variable (h : a ≤ b) (hb : b.mass ≤ w)
include h hb

theorem gCut_inf (x y : L.unary.pred X) :
    hl.tapeArc.gCut w a b (x ⊓ y) =
      hl.tapeArc.gCut w a b x ⊓ hl.tapeArc.gCut w a b y := by
  apply L.D.sub.incl.injective
  simp only [hl.incl_gCut hb, L.D.sub.incl.app_inf]
  exact (hl.layers h hb).inf (wire_core x) (wire_core y)

theorem gCut_sup (x y : L.unary.pred X) :
    hl.tapeArc.gCut w a b (x ⊔ y) =
      hl.tapeArc.gCut w a b x ⊔ hl.tapeArc.gCut w a b y := by
  apply L.D.sub.incl.injective
  simp only [hl.incl_gCut hb, L.D.sub.incl.app_sup]
  exact (hl.layers h hb).sup (wire_core x) (wire_core y)

theorem gCut_map (f : Mor X Y) (x : L.unary.pred X) :
    hl.tapeArc.gCut w a b (L.unary.map f x) =
      L.unary.map (f ▷ₐ hl.wire w) (hl.tapeArc.gCut w a b x) ⊔ hl.tapeArc.den w b Y := by
  apply L.D.sub.incl.injective
  rw [hl.incl_gCut hb, inclMap, L.D.sub.incl.app_sup, inclMap, hl.incl_gCut hb,
    generic_right, incl_tapeArc_den]
  exact (hl.layers h hb).push (wire_core x) Y.property (Bundle.integral_map _ _ f)

theorem gCut_pre (f : Mor X Y) (x : L.unary.pred Y) :
    hl.tapeArc.gCut w a b (L.unary.pre f x) =
      L.unary.pre (f ▷ₐ hl.wire w) (hl.tapeArc.gCut w a b x) ⊓ hl.tapeArc.den w a X := by
  apply L.D.sub.incl.injective
  rw [hl.incl_gCut hb, inclPre, L.D.sub.incl.app_inf, inclPre, hl.incl_gCut hb,
    generic_right, incl_tapeArc_den]
  exact (hl.layers h hb).pull (wire_core x) X.property (Bundle.integral_map _ _ f)

end

theorem tape_thin (x : L.unary.pred X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : L.Z), ∃ c > (0 : ℝ), ∀ {w : NNReal} {a b : Profile L.K}, a ≤ b →
      b.mass ≤ w → ∀ z, (b-a).Thin U c z →
      dist (hl.tapeArc.gCut w a b x)
        (hl.tapeArc.capsule w a b (L.D.action.act z x)) ≤
      t.mult * (b-a).mass * ε := by
  obtain ⟨U,hU,c,hc,t⟩ := hl.generic.thin (wire_core x) ε hε
  refine ⟨U,hU,c,hc, ?_⟩
  intro w a b h hb z hz
  rw [← L.D.sub.incl.dist_app, hl.incl_gCut hb, Arc.capsule, L.D.sub.incl.app_sup,
    L.D.sub.incl.app_inf, L.D.sub.incl.app_cyl, incl_tapeArc_den, incl_tapeArc_den,
    ← L.D.eval_incl, L.eval_eq_act, wires_cyl]
  exact t (P₀ := .tape) h hb hz

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
