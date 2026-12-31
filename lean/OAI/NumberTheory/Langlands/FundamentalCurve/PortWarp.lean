module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Survey
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SoundBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Warp
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Good.GridBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.ActiveRead
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RopeApprox
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.GridWarp
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ForecastRotate

/-! # Covariance at all ports. -/

noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Grid
variable {α β : Type}

private def adjust (r : ℝ) : Grid α β → Grid α β
  | .mark u => .mark (r*u)
  | .row x => .row x
  | .col x => .col x

private theorem unfold_adjust {C : Ac.{0}} [Tensor C] {S : WireSys C}
    (p : WinRead S) {X : C} (m : ℝ) {r : ℝ} (hr : 0 < r)
    (t : LatExpr (Grid α β)) (h : α → S.pred X) (v : β → S.pred X) :
    p.voids m (t.map (adjust r)) h v = r * p.voids (m*r) t h v := by
  have e : (fun i => p.cell m h v (adjust r i)) = p.cell (m*r) h v := by
    funext i
    cases i <;> simp only [adjust, WinRead.cell, mul_assoc]
  unfold WinRead.voids
  rw [LatExpr.eval_map, e, ← div_div, mul_div_cancel₀ _ hr.ne']

end OAI.NumberTheory.Langlands.FundamentalCurve.Grid

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

namespace Port

variable (P : T.Port y i) (ζ : P.Pt)

omit [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
public theorem coprime (q) : P.v.Coprime (P.e.base.P.place q) := by
  have h : P.e.m.place (B.prime q) = P.e.base.P.place q := P.valid.preserves.place ..
  intro a b a' b'
  have t : P.e.m.IsFresh (P.v.window a b) := P.good.fresh ..
  exact (t.zero_tensor ((B.prime q).window a' b')).of_iso
    ((IsoA.refl _).tensor (P.e.m.windowIso h a' b').symm)

public theorem sound (A : T.Atlas) [A.Valid] (s : ℝ) :
    Atlas.SoundBook (A.page y y) (P.read ζ s).sp where
  renders := P.e.renders_vertical A _ _ _
  travels f q := P.e.travels_vertical A _ _ _ f (P.coprime q)

private theorem rebase {b : T.PortBeacon (T.prod J)} (l : b.Levelled) (k : b.BeamLaw (.id _) i)
    (z g : T.Z) (hz : P.addr ζ = g⁻¹ * z) (s : ℝ) {α β} (t : LatExpr (Grid α β))
    (h : α → (T.prod J).pred X) (hh : ∀ a, (T.const y).mem (h a))
    (v : β → T.unary.pred X) :
    (P.read ζ (scale g * s)).voids (scale g) t h
      (fun a => T.axis y (T.D.action.act g (v a))) = b.forecast z s t h v := by
  have hr := scale_pos g
  have e := P.exact_grid l k h hh (fun a => T.D.action.act g (v a)) ζ
    (scale g * s) (t.map (Grid.adjust (scale g)))
  rw [unfold_adjust _ _ hr, one_mul, hz] at e
  refine mul_left_cancel₀ hr.ne' (e.trans ?_)
  refine tendsto_nhds_unique_of_eventuallyEq ((l.regular ..).2 _)
    (((l.regular ..).2 _).const_mul _) (Eventually.of_forall fun j => ?_)
  have heat : b.heatAt j (g⁻¹ * z) * scale g = b.heatAt j z := by
    rw [PortBeacon.heatAt, PortBeacon.heatAt, scale_mul, scale_inv,
        mul_assoc, mul_comm _ (scale g), mul_inv_cancel_left₀ hr.ne']
  have lift (x : T.unary.pred X) :
      b.lift j (g⁻¹ * z) (T.D.action.act g x) = b.lift j z x := by
    rw [PortBeacon.lift, PortBeacon.lift, ← T.D.action.act_mul_app, ← mul_assoc, mul_inv_cancel_left]
  simp only [PortBeacon.flash, unfold_adjust _ _ hr, lift, ← mul_assoc, heat]

public theorem warp {y' i' : I} (P' : T.Port y' i') (ζ' : P'.Pt)
    (f : (T.prod J).Emb (T.prod I)) (a g : T.Z)
    (hc : ∀ {X} {x : (T.prod J).pred X}, (T.const y).mem x → (T.const y').mem (f x))
    (hi : ∀ {X} (x : T.unary.pred X), f (T.axis i x) = T.axis i' (T.D.action.act a x))
    (hy : ∀ {X} (x : T.unary.pred X), f (T.axis y x) = T.axis y' (T.D.action.act g x))
    (hz : P'.addr ζ' = g⁻¹ * P.addr ζ * a) :
    Warp (P.read ζ) (P'.read ζ') f.app (scale g) := by
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  refine grid_warp (P.line ζ).good (P'.line ζ').good _ (scale_pos g)
    (T.const y) (T.axis y) (fun s => A.sound_dense (P.sound ζ A s)) ?_
  intro s X α β t h v hh
  rcases le_total s 0 with hs | hs
  · rw [((P.line ζ).good s).voids_zero hs, ((P'.line ζ').good _).voids_zero
      (mul_nonpos_of_nonneg_of_nonpos (scale_pos g).le hs)]
  obtain ⟨b,l,k⟩ := T.exists_survey i
  obtain ⟨b',l',k'⟩ := T.exists_survey i'
  rw [mul_assoc] at hz
  simp only [hy]
  rw [P'.rebase _ l' k' _ _ hz _ _ _ (fun x => hc (hh x)), PortBeacon.rotate f a hi l k l' k' _ hs]
  exact (P.exact_grid l k h hh v ζ s t).symm

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
