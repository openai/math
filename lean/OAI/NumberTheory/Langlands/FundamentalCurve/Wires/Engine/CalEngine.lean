module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.FrameEngine
public import OAI.NumberTheory.Langlands.ED.Scalar.Calibration
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Valid.Realize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.QPost

/-! # Engine calibration from bundle calibration -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

open ArithmeticIntersections ED Forms

variable [Division] {G : Ground} {A : Arena G} {k : Type} [Field k] [Algebra K0 k]
variable [Points k] [Points.HeightAPI k] [Points.FramesAPI k]
variable {W : Wires A k} [W.Laws] {R : Arith} {e : W.Engine R}
variable {s : Scalar R}

public theorem calibrated_of (he : e.Valid)
    (hw : ∀ X, 0 < W.size X → (W.meter X).Priced)
    (ha : ∀ {P} (L : Arith.Form P), (L.meter e.scalar).Priced)
    (hc : s.Calibration e.scalar) :
    e.Calibrated s := by
  intro d _ X B D p ρ hr x
  let := (hw X hr.pos).regular
  let := (hw X hr.pos).carries
  let := (ha (e.form X)).regular
  let := (ha (e.form X)).carries
  let σ := (he.realize X).comp ρ
  have hσ : ((e.form X).meter e.scalar).Rational σ :=
    fun x => he.rat_realize (hr.rat x)
  have hq := Meter.q_post_eq _ hr.rat hσ
    (fun x hx => he.height_realize_of_nonneg hx (W.score.height_nonneg hx))
  have heq : (e.bundle X).meter e.scalar = (e.form X).meter e.scalar := by
    erw [Arith.Bundle.meter, Arith.Form.form_rep]
  rw [← hq]
  erw [← heq] at hσ ⊢
  exact hc hr.horizontal hσ hr.presents _

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
