module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Survey
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! # Passive covariance of forecast. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Combinatorics.Langlands
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [SurveyCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
open WireSys Grid WinRead

omit [B.R.NeutralTensor] [SurveyCore] [B.Valid] [T.Valid] in
private theorem sep {p q : T.Z → ℝ} (hp : Continuous p) (hq : Continuous q) (z)
    (h : ∀ U : Profile.Cell T.K, ∫ x in U, p x ∂kappa T.K = ∫ x in U, q x ∂kappa T.K) :
    p z ≤ q z := by
  by_contra! hx
  obtain ⟨a,ha,ha'⟩ := exists_between hx
  obtain ⟨c,hc,hc'⟩ := exists_between ha'
  obtain ⟨U,_,_,hu,m⟩ := Profile.Cell.exists_mem (z := z)
    (((isOpen_lt hq continuous_const).inter (isOpen_lt continuous_const hp)).mem_nhds ⟨ha,hc'⟩)
  have int {p : T.Z → ℝ} (hp : Continuous p) : IntegrableOn p U (kappa T.K) :=
    (hp.continuousOn.integrableOn_compact U.compact).mono_set subset_closure
  have h₁ := setIntegral_mono_on (int continuous_const) (int hp) U.measurableSet_coe
    (fun x hx => (hu (subset_closure hx)).2.le)
  have h₂ := setIntegral_mono_on (int hq) (int continuous_const) U.measurableSet_coe
    (fun x hx => (hu (subset_closure hx)).1.le)
  rw [h, setIntegral_const, smul_eq_mul] at h₁
  rw [setIntegral_const, smul_eq_mul] at h₂
  exact (mul_lt_mul_of_pos_left hc m).not_ge (h₁.trans h₂)

variable {α β : Type} {j : I}
    (f : (T.prod J).Emb (T.prod I)) (a : T.Z)
    (hf : ∀ {X} (x : T.unary.pred X), f (T.axis i x) = T.axis j (T.D.action.act a x))
include hf

private theorem plate (A : T.Atlas) [A.Valid] {U : Profile.Cell T.K} {w : NNReal} {s : ℝ}
    (hw : (U.layer s).mass ≤ w) (t : LatExpr (Grid α β))
    (h : α → (T.prod J).pred X) (v : β → T.unary.pred X) :
    f (t.eval (A.plate i U s w h v)) =
      t.eval (A.plate j (U.right a) s w (fun x => f (h x)) v) := by
  apply LatExpr.eval_rel t (fun x y => f x = y)
  · rintro x y _ _ rfl rfl; rw [f.app_sup]
  · rintro x y _ _ rfl rfl; rw [f.app_inf]
  have k {Y} (x : T.unary.pred Y) : f (T.axis i x) = T.actAt j a (T.axis j x) :=
    (hf _).trans (T.actAt_axis ..).symm
  rintro (_|_|_) <;> simp only [Atlas.plate, Profile.Cell.layer_right]
  · rw [f.app_cyl]
  · rw [← (A.axisUnary_result i).jet hw, k, (A.axisUnary_result j).jet hw,
      (A.vertical_result j).act_y hw]
  · rw [f.app_lcyl, ← (A.axisUnary_result i).kernel, k, (A.axisUnary_result j).kernel,
      A.actAt_kernel, Profile.right_inf]

public theorem PortBeacon.rotate
    {b : T.PortBeacon (T.prod J)} (l : b.Levelled) (k : b.BeamLaw (.id _) i)
    {b' : T.PortBeacon (T.prod I)} (l' : b'.Levelled) (k' : b'.BeamLaw (.id _) j)
    (z : T.Z) {s : ℝ} (hs : 0 ≤ s)
    (t : LatExpr (Grid α β)) (h : α → (T.prod J).pred X) (v : β → T.unary.pred X) :
    b'.forecast (z * a) s t (fun x => f (h x)) v = b.forecast z s t h v := by
  let p x := b.forecast x s t h v
  let q x := b'.forecast x s t (fun x => f (h x)) v
  have hp : Continuous p := (l.regular ..).1
  have hq : Continuous (fun x => q (x*a)) := (l'.regular ..).1.comp (continuous_id'.mul_const _)
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  have eq (U : Profile.Cell T.K) : ∫ x in U, p x ∂kappa T.K = ∫ x in U, q (x*a) ∂kappa T.K := by
    let w : NNReal := ⟨(U.layer s).mass, Profile.mass_nonneg _⟩
    have hw : (U.layer s).mass = w := rfl
    have hw' : ((U.right a).layer s).mass = w := by
      rw [Profile.Cell.layer_right, Profile.mass_right, hw]
    have e := (measurePreserving_mul_right (kappa T.K) a).setIntegral_preimage_emb
      (Homeomorph.mulRight a).measurableEmbedding q (U.right a)
    have g : (· * a) ⁻¹' (U.right a) = (U : Set T.Z) :=
      Set.ext fun x => (Profile.Cell.mem_right _).trans (by rw [mul_inv_cancel_right]; rfl)
    rw [g] at e
    rw [e]
    refine mul_left_cancel₀ A.tapeValid.mult_pos.ne' ?_
    refine (k.sector A hs hw t h v).symm.trans (Eq.trans ?_ (k'.sector A hs hw' t _ v))
    simpa only [plate f a hf A hw.le, f.app_top, Emb.id_app] using
      (f.gap_app ⊤ (t.eval (A.plate i U s w h v))).symm
  exact le_antisymm (sep hq hp z (fun U => (eq U).symm)) (sep hp hq z eq)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
