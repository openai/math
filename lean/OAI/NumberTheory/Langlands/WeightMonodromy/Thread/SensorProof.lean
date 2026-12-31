module

public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Energy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convex seam estimate; completion of SensorAPI

Pairwise bills, via the exponential transformation and second-order
expansion, compare squared distances.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Real _root_.MeasureTheory Filter Topology Tensor

variable {K : Type} [Field K] {T : Thermal K} [ThreadAPI]

namespace Panel

variable [SheetAPI] {M : Model T} {A} {x y : Panel T A}

omit [ThreadAPI] in
private lemma net_eq (x y : Panel T A) (J i w)
    (h : ↑(T.price x.raw y.raw J i w).toReal = T.price x.raw y.raw J i w) :
    x.net y J i w = ↑((T.price x.raw y.raw J i w).toReal / i.s) := by
  rw [EReal.coe_div, h, price_tile]
  symm
  rw [EReal.div_eq_iff (by simp) (by simp) (by simpa using i.s_pos.ne')]
  exact mul_comm _ _

private def expan (x y : Panel T A) (d J : ℝ) :=
  J^2 * (exp (d/J^2) * T.Q x.raw y.raw J - 1)

omit [SheetAPI] [ThreadAPI] in
private lemma expan_lim (hx : x.Valid M) (hy : y.Valid M) (d : ℝ) :
    Tendsto (expan x y d) atTop (𝓝 (dist (x.pt M) (y.pt M) ^ 2 / 2 + d)) := by
  have h : Tendsto (fun J => J ^ 2 * (T.Q x.raw y.raw J - 1))
      atTop (𝓝 (dist (x.pt M) (y.pt M) ^ 2 / 2)) := by
    have h := M.expansion hx.good hy.good
    have e : rk (M.pt x.raw) = rk (M.pt y.raw) := hx.rank.trans hy.rank.symm
    simpa [e, pt] using h
  have g : Tendsto (fun J => exp (d / J^2)) atTop (𝓝 1) := by
    rw [← exp_zero]
    exact (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))).rexp
  rw [← one_mul (_/2)]
  refine ((g.mul h).add (tendsto_exp_negSq d)).congr (fun J => ?_)
  rw [expan]
  ring

variable {B C} {x₁ y₁ : Panel T B} {x₂ y₂ : Panel T C}

private lemma expan_le (hx : x.Valid M) (hy : y.Valid M)
    (hx₁ : x₁.Valid M) (hy₁ : y₁.Valid M)
    (hx₂ : x₂.Valid M) (hy₂ : y₂.Valid M)
    {a b D J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hJ : 0 < J)
    (h : ∀ᶠ i in omega.f, ∀ w,
      x.net y J i w ≤
        (a : EReal) * x₁.net y₁ J i w + (b : EReal) * x₂.net y₂ J i w +
        ↑(D/(2*i.s*J))) :
    expan x y (-D/2) J ≤ a * expan x₁ y₁ 0 J + b * expan x₂ y₂ 0 J := by
  suffices hq : exp (-D/2/J^2) * T.Q x.raw y.raw J ≤
      a * T.Q x₁.raw y₁.raw J + b * T.Q x₂.raw y₂.raw J by
    unfold expan
    rw [zero_div, exp_zero]
    have h' := mul_le_mul_of_nonneg_left hq (sq_nonneg J)
    linarith only [h', congrArg (J^2 * ·) hab]
  refine le_of_tendsto_of_tendsto ((T.rawLaw.tendsto_Q hx.good hy.good hJ).const_mul _)
    (((T.rawLaw.tendsto_Q hx₁.good hy₁.good hJ).const_mul a).add
      ((T.rawLaw.tendsto_Q hx₂.good hy₂.good hJ).const_mul b)) ?_
  filter_upwards [h, Thermal.rectangle hx.good hy.good hJ,
    Thermal.rectangle hx₁.good hy₁.good hJ,
    Thermal.rectangle hx₂.good hy₂.good hJ] with i hi h₀ h₁ h₂
  change _ * (∫ w, T.rect _ _ J i w ∂_) ≤
    a * (∫ w, T.rect _ _ J i w ∂_) + b * (∫ w, T.rect _ _ J i w ∂_)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₁.1.const_mul _) (h₂.1.const_mul _)]
  refine integral_mono (h₀.1.const_mul _) ((h₁.1.const_mul _).add (h₂.1.const_mul _)) (fun w => ?_)
  specialize hi w
  rw [net_eq _ _ _ _ _ (h₀.2 w), net_eq _ _ _ _ _ (h₁.2 w), net_eq _ _ _ _ _ (h₂.2 w),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hi
  simp only [Thermal.rect, ← exp_add]
  have e (s t : ℝ) : exp (a*s+b*t) ≤ a * exp s + b * exp t :=
    convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
  refine (exp_le_exp.mpr ?_).trans (e _ _)
  have hs := i.s_pos
  field_simp at hi ⊢
  linarith

theorem convex_bound
    (hx : x.Valid M) (hy : y.Valid M)
    (hx₁ : x₁.Valid M) (hy₁ : y₁.Valid M)
    (hx₂ : x₂.Valid M) (hy₂ : y₂.Valid M)
    {a b D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ i in omega.f, ∀ w,
      x.net y J i w ≤
        (a : EReal) * x₁.net y₁ J i w + (b : EReal) * x₂.net y₂ J i w +
        ↑((D+ε)/(2*i.s*J))) :
    dist (x.pt M) (y.pt M) ^ 2 ≤
      a * dist (x₁.pt M) (y₁.pt M) ^ 2 + b * dist (x₂.pt M) (y₂.pt M) ^ 2 + D := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have cmp := le_of_tendsto_of_tendsto (expan_lim hx hy (-(D+ε)/2))
    (((expan_lim hx₁ hy₁ 0).const_mul a).add ((expan_lim hx₂ hy₂ 0).const_mul b))
    (by
      filter_upwards [h ε hε, eventually_gt_atTop 0] with J h hJ
      exact expan_le hx hy hx₁ hy₁ hx₂ hy₂ ha hb hab hJ h)
  linarith only [cmp]

end Panel


open Bose

variable (M : Model T) [LMS.CenterAPI.{0}]

private lemma transfer {A : Row Wires} {L} {x : T.Raw A} {y : Panel T L}
    (hx : x.Good) (hr : rk (M.pt x) = 0) (hc : M.sys.Centered (M.pt x))
    (e : A.Iso (register (replica L)))
    (h : ∀ᶠ i in omega.f, ∀ t, (x.act e).dn i t = y.raw.dn i t ∧
      (x.act e).up i t = y.raw.up i t) :
    y.Valid M ∧ y.pt M = M.sys.act e (M.pt x) := by
  have hpt : y.pt M = M.sys.act e (M.pt x) :=
    (M.pt_congr (hx.act e) h).symm.trans (M.pt_act hx e)
  refine ⟨⟨(hx.act e).congr h, ?_, ?_⟩, hpt⟩
  · rw [hpt,M.sys.rk_act,hr]
  · rw [hpt]
    exact M.sys.cen.act e hc

variable [SheetAPI] [FreshWindowAPI] [BetaAPI]

private lemma law_proof : SensorLaw M where
  price := price_tile
  gate hx e := transfer M hx.good hx.rank hx.centered _ (gate_tile _ _)
  prod := by
    intro A B x y hx hy
    unfold Panel.pt
    rw [← M.pt_mul hx.good hy.good]
    refine transfer M (hx.good.mul hy.good) ?_ ?_ _ (product_tile _ _)
    · rw [M.pt_mul hx.good hy.good,M.sys.rk_mul]
      exact (congrArg₂ (· + ·) hx.rank hy.rank).trans (add_zero _)
    · rw [M.pt_mul hx.good hy.good]
      exact M.sys.cen.mul hx.centered hy.centered
  convex := Panel.convex_bound
  valid L _ _ hy B _ hf := Thermal.sensor_valid L B M hy hf
  metric L _ _ hy B C _ _ hf := Thermal.varies_metric L B C (fun _ => hy) M hf
  body_zero L := by
    rw [Panel.pt,Thermal.body_raw,Thermal.zero_polygon,M.pt_zero]

public theorem sensorAPI_proof : SensorAPI where
  law M := law_proof M

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
