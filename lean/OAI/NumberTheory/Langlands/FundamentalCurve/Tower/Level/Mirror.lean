module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Facing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameLevel
import OAI.NumberTheory.Langlands.FundamentalCurve.Valor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Image
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory

/-!
# Calibration from stable projection
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED Pairing Forms HeckeLFunctions Spool
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k]
variable [Points B.k] [Points.FramesAPI B.k]
variable {L : T.Level} [L.CoreScores] [L.Running]
variable {H : Harmonic L.ground.K} {m : Metering (L.groundKit H)}
variable {i : H →ₗᵢ[ℂ] L.height}
local notation "K" => (L.groundKit H)

omit [L.Running] in
lemma engine_inner_re [L.HasToSt] (v : L.height) (w : B.heightScalar.H)
    (hw : L.engine.Visible B.heightScalar w) :
    (⟪L.toSt v, L.engine.toSt B.heightScalar L.frame (L.score.meter B.k) w⟫_ℂ).re =
      (⟪v.val, w⟫_ℂ).re := by
  let t := L.engine.toSt B.heightScalar L.frame (L.score.meter B.k)
  have hv := L.echoes.le_visible v.property
  have hw := L.engine.visible_mem _ hw
  change (⟪t v.val, t w⟫_ℂ).re = _
  let E := L.engine.visible B.heightScalar
  let g : E →ₗᵢ[ℂ] _ := ⟨t.toLinearMap.comp E.subtype, fun x =>
    L.engine_toSt.norm_eq x.val x.property⟩
  exact congrArg Complex.re (g.inner_map_map ⟨_,hv⟩ ⟨_,hw⟩)

variable [Points.HeightAPI B.k] [L.Outlook] [L.HasToSt]

/-- The measured row calculation on a hard spool before marking. -/
lemma snapshot {d : Type} [Fintype d] {D : Diagram d L.H.B}
    {X : B.R.NG} {g : Gauge D (L.wire X)}
    {C : CommAlgCat.{0} B.k} {p : Framed B.k d C}
    {ρ : C →ₐ[B.k] (hard L X).End} {f : (hard L X).End →ₐ[B.k] B.model.R}
    [(L.score.meter B.k).Regular] [(L.score.meter B.k).Carries (L.score.meter B.k).height]
    (st : L.frame.WireStable (L.score.meter B.k))
    (hd : L.hScalar.Horizontal D) (hg : g.Strict)
    (hr : g.Reads p (fun c => KEnd.hom (ρ c)))
    (hs : ∀ c, (L.wire X).Strict (L.wire X) (KEnd.hom (ρ c)))
    (hf : (hard L X).Placed f)
    (x : d → GaussRat) (v : L.height) :
    let y := GaussRat.toComplex ∘ x
    (L.score.meter B.k).q (f.comp ρ) (p.phi x) = (gram D y y).re ∧
    (⟪L.toSt v, (L.score.meter B.k).v B.model (f.comp ρ) (p.phi x)⟫_ℂ).re =
      (⟪v.val,B.heightScalar.vec (L.realDiagram D) y⟫_ℂ).re := by
  obtain ⟨f,gf,rfl⟩ := hf
  let τ := (hard L X).sendEnd.comp ρ
  have ht : (L.wires.meter X).Rational τ := by
    intro c
    change (L.wires.meter (hard L X).tag).rat ((hard L X).sendEnd _)
    rw [rat_sendEnd,meter_rat]
    exact (hs c).rat
  have read : L.engine.Read B.heightScalar (L.realDiagram D) p τ := by
    apply L.read_of_strict hd gf.pos ht hg
    intro U V a
    erw [hr a]
    change _ = KEnd.hom ((hard L X).sendEnd _)
    rw [hom_sendEnd,send_hard]
    rfl
  intro y
  have : Scores.Play (W := L.wires.Live) B.model L.score := CoreScores.play (L := L)
  constructor
  · have e := (gf.embeds L.frame_good).q_comp ht (p.phi x)
    exact e.trans ((L.engine_calibrated read x).trans
      (congrArg Complex.re (Outlook.gram_realize hd _ _)))
  · have e := gf.v_eq L.frame_good.toSound st ht (p.phi x)
    have k := e.trans (L.engine_toSt.read read x).symm
    change (⟪L.toSt v, (L.score.meter B.k).v B.model (f.comp τ) (p.phi x)⟫_ℂ).re = _
    rw [k]
    exact engine_inner_re v _ (read.sees x).visible

open _root_.CategoryTheory
attribute [local instance low] InnerProductSpace.complexToReal

/-- The projection hypothesis is immediate if `i` is tautological and
stable projection is chosen inverse to the surjective `toSt`. -/
public theorem facing_of_projection (st : L.frame.WireStable (L.score.meter B.k))
    (hv : m.Valid) (hp : m.perp = L.transverseFee)
    (proj : ∀ (C : CommAlgCat.{0} B.k) (τ : C →ₐ[B.k] B.model.R) (p : Phi C)
      (v : H), ⟪v,m.vmap τ p⟫_ℝ =
        (⟪L.toSt (i v), (L.score.meter B.k).v B.model τ p⟫_ℂ).re) :
    Facing m i where
  valid := hv
  perp := hp
  range := by
    intro d _ D X g C p ρ n z φ f hd hg hr hs hf he x v
    have : (L.score.meter B.k).Regular := hv.regular
    have : (L.score.meter B.k).Carries (L.score.meter B.k).height := hv.total
    obtain ⟨hq,hw⟩ := snapshot st hd hg hr hs hf x (i v)
    let τ := (K).eval ((K).ord n) z
    let α : C ⟶ (K).A ((K).ord n) := CommAlgCat.ofHom φ
    have et : τ.comp α.hom = f.comp ρ := AlgHom.ext he
    have ht : ∀ c, (K).s.Strict (τ c) := fun _ => hv.toValid.strict _ _ _
    have ht' : (L.score.meter B.k).Rational τ := fun c => (ht c).rat
    rw [← et] at hq hw
    rw [Framed.phi_map,rowDefect,i.norm_map]
    change (L.score.meter B.k).q τ (Phi.map α (p.phi x)) + ‖v‖ ^ 2 -
      2 * ⟪m.vmap τ (Phi.map α (p.phi x)), v⟫_ℝ = _
    rw [← ht'.q_comp α, hq, ← hv.vmap_comp τ ht α,real_inner_comm,proj,hw]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
