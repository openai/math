module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDolbeault
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-! # The Cauchy–Riemann equations for smooth forms

The pure (p,0) parts of any `dbar`-closed form are holomorphic. We
show this directly by reading the derivative off the symbol after
contraction. This also recovers holomorphy of closed (p,0) forms,
as well as the description of the `dbar` kernel on functions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open Wirtinger OAI.NumberTheory.Transcendence.Analytic
open scoped QuickTower

namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]

lemma twist10_contract_symbol_minus (T : E →L[ℝ] Ext E) (v : E) :
    twist 1 0 (contract v (symbol (minus T))) =
      twist 1 0 (minus T v) := by
  let b := complexFinBasis E
  rw [symbol_minus b, map_sum, map_sum]
  conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
  simp [contract_ι_mul, twist_ι_minus (Cov.isMinus_bar_dz _ _),
    Cov.dz_apply]

variable {α : E → Ext E} {x : E}

lemma minus_fderiv_holo (ha : DifferentiableAt ℝ α x) (v : E) :
    minus (fderiv ℝ (fun y => twist 1 0 (α y)) x) v =
      twist 1 0 (contract v (dbar α x)) := by
  rw [minus_fderiv_post_linear _ ha, dbar_symbol, twist10_contract_symbol_minus]

lemma differentiableAt_holo (ha : DifferentiableAt ℝ α x) (h : dbar α x = 0) :
    DifferentiableAt ℂ (fun y => twist 1 0 (α y)) x := by
  rw [Wirtinger.differentiableAt_iff (ha.post_linear (twist 1 0))]
  ext
  simp [minus_fderiv_holo ha, h]

lemma analyticity (ha : DifferentiableAt ℝ α x) {p : ℤ}
    (ht : ∀ᶠ y in 𝓝 x, (α y).HasType p 0) :
    DifferentiableAt ℂ α x ↔ dbar α x = 0 := by
  refine ⟨dbar_eq_zero, fun h => (differentiableAt_holo ha h).congr_of_eventuallyEq ?_⟩
  filter_upwards [ht] with y hy
  simp [hy.twist_eq]

end Ext

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
  {U : Opens X} {α : Form X U} {P : E → X} {x : E}

/-- The holomorphic parts of any ∂̄-closed form have analytic coefficients
in all holomorphic charts and indeed on all holomorphic plots. -/
theorem analyticAt_twist_eval (h : dbar α = 0)
    (hp : HolAt P x) (ht : Tests U P x) :
    AnalyticAt ℂ (fun y => Ext.twist 1 0 (α.eval P y)) x := by
  have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
  rw [analyticAt_iff]
  filter_upwards [hp.eventually, ht.eventually] with y hp' ht'
  exact Ext.differentiableAt_holo (α.differentiableAt_eval ht')
    (by rw [← eval_dbar _ hp' ht', h, eval_zero])

theorem HasType.analyticAt_eval {p : ℤ} (ha : α.HasType p 0)
    (h : Form.dbar α = 0) (hp : HolAt P x) (ht : Tests U P x) :
    AnalyticAt ℂ (α.eval P) x :=
  (analyticAt_twist_eval h hp ht).congr
    (hp.eventually.mono fun y hy => by simp [(ha.eval hy).twist_eq])

theorem analyticAt_value (h : dbar α = 0)
    (hp : HolAt P x) (ht : Tests U P x) :
    AnalyticAt ℂ (α.value ∘ P) x := by
  refine ((Ext.aug.toLinearMap.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_twist_eval h hp ht)).congr ?_
  filter_upwards [ht.eventually] with y hy
  simp [aug_eval _ hy.smoothAt]

theorem holOn_value_of_dbar_eq_zero (h : dbar α = 0) : HolOn α.value U := by
  intro y hy
  obtain ⟨_,e,he⟩ := CManifold.exists_dim y
  rw [← e.left_inv he, ← e.symm.regAt_comp_iff le_rfl (e.map_source he)]
  exact holAt_of_analyticAt (analyticAt_value h (e.symm_regAt (e.map_source he)) (e.tests_symm he hy))

theorem HasDeg.holOn_value (ha : α.HasDeg 0)
    (ht : (Form.d α).HasType 1 0) : HolOn α.value U :=
  holOn_value_of_dbar_eq_zero
    (by rw [ha.type_zero.hdeg.dbar_eq, ht.hdeg.hproj_eq, ite_eq_right (by decide)])

theorem HasDeg.dbar_eq_zero_iff (ha : α.HasDeg 0) :
    Form.dbar α = 0 ↔ HolOn α.value U :=
  ⟨holOn_value_of_dbar_eq_zero, fun h => by
    rw [← ha.ofFun_value]
    exact dbar_ofFun h⟩

theorem dbar_ofFun_eq_zero_iff {f : X → ℂ} (hf : SmoothOn f U) :
    dbar (ofFun f hf) = 0 ↔ HolOn f U :=
  ⟨fun h _ hx => (holOn_value_of_dbar_eq_zero h hx).congr
    ((U.isOpen.eventually_mem hx).mono fun _ hy => value_ofFun hy),
    fun h => dbar_ofFun h⟩

theorem HasType.dbar_eq_zero_iff_analytic [CManifold E]
    {D : Opens E} {β : Form E D} {p : ℤ} (ha : β.HasType p 0) :
    Form.dbar β = 0 ↔ AnalyticOnNhd ℂ (β.eval id) D := by
  refine ⟨fun h _ hx => ha.analyticAt_eval h holAt_id (Tests.id hx), ?_⟩
  intro h
  refine ext_model fun x hx => ?_
  rw [eval_zero, eval_dbar _ holAt_id (Tests.id hx)]
  exact Ext.dbar_eq_zero (h x hx).differentiableAt

end Form
end OAI.NumberTheory.Transcendence.Analytic
