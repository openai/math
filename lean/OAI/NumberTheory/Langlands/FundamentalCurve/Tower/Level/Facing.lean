module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AlignUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Placed
public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.FramesAPI

/-!
# The calibration target for placed frames
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

@[expose] public section

open ArithmeticIntersections ED Pairing Forms HeckeLFunctions Spool
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {L : T.Level} [L.CoreScores] [L.Running]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
variable {i : H →ₗᵢ[ℂ] L.height}
local notation "K" => (L.groundKit H)


attribute [local instance low] InnerProductSpace.complexToReal

/-- Compatible metering: perp equals transverse fee, and for
placed single-wire measurements the displacement in the marking
space is calibrated by horizontal Gram defect. -/
structure Facing (m : Metering K) (i : H →ₗᵢ[ℂ] L.height) : Prop where
  valid : m.Valid
  perp : m.perp = L.transverseFee
  range {d : Type} [Fintype d] {D : Diagram d L.H.B}
      {X : B.R.NG} {g : Gauge D (L.wire X)}
      {C : CommAlgCat.{0} B.k} {p : Framed B.k d C}
      {ρ : C →ₐ[B.k] (hard L X).End}
      {n : ℕ} {z : (K).Pose n} {φ : C →ₐ[B.k] (K).A ((K).ord n)}
      {f : (hard L X).End →ₐ[B.k] B.model.R} :
    L.hScalar.Horizontal D → g.Strict →
    g.Reads p (fun c => KEnd.hom (ρ c)) →
    (∀ c, (L.wire X).Strict (L.wire X) (KEnd.hom (ρ c))) →
    (hard L X).Placed f →
    (∀ c, (K).eval ((K).ord n) z (φ c) = f (ρ c)) →
    ∀ (x : d → GaussRat) (v : H),
      (K).q ((K).ord n) z ((p.map φ).phi x) + ‖v‖ ^ 2 -
        2 * ⟪m.shadow ((K).ord n) z ((p.map φ).phi x), v⟫_ℝ =
        L.rowDefect D x (i v)

lemma Facing.calibrated (h : Facing m i) {d : Type} [Fintype d] {D : Diagram d L.H.B}
      {X : B.R.NG} {g : Gauge D (L.wire X)}
      {C : CommAlgCat.{0} B.k} {p : Framed B.k d C}
      {ρ : C →ₐ[B.k] (hard L X).End}
      {n : ℕ} {φ : C →ₐ[B.k] (K).A ((K).ord n)}
      {f : (hard L X).End →ₐ[B.k] B.model.R} :
    L.hScalar.Horizontal D → g.Strict →
    g.Reads p (fun c => KEnd.hom (ρ c)) →
    (∀ c, (L.wire X).Strict (L.wire X) (KEnd.hom (ρ c))) →
    (hard L X).Placed f →
    (∀ c, (K).eval ((K).ord n) 1 (φ c) = f (ρ c)) →
    ∀ (x : d → GaussRat) (v : H),
      dist ((m.marking ((K).ord n)).put ((p.map φ).phi x))
        ((m.marking ((K).ord n)).embed v) ^ 2 = L.rowDefect D x (i v) := by
  intro hd hg hr hs hf he x v
  rw [h.valid.inner_scheme]
  exact h.range hd hg hr hs hf he x v

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
