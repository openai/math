module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Cusp
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PointTest
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Integral
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun

/-!
# Differentials on the modular curve

To a weight-two cusp form f for Γ₁(M), associate a smooth (in fact holomorphic)
differential on the compact modular curve, pulling back to `τ f dz`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry UpperHalfPlane Metric Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open Modular Analytic

variable {M : ℕ} (S : CurveModel M)

def dz : Ext ℂ := Ext.ι (ContinuousLinearMap.id ℝ ℂ)

theorem dz_ne_zero : dz ≠ 0 := by
  intro h
  rw [dz, ← Ext.ι.map_zero, Ext.ι_inj] at h
  exact one_ne_zero (DFunLike.congr_fun h 1)

theorem smul_dz_inj {a b : ℂ} (h : a • dz = b • dz) : a = b :=
  sub_eq_zero.mp ((smul_eq_zero_iff_left dz_ne_zero).mp (by rw [sub_smul, h, sub_self]))

theorem fderiv_dz {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' z) :
    Ext.ι (fderiv ℝ g z) = g' • dz := by
  rw [dz, ← map_smul, Ext.ι_inj, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact DFunLike.ext _ _ fun w => mul_comm w g'

theorem pull_dz {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' z) :
    Ext.pull (fderiv ℝ g z) dz = g' • dz := by
  rw [← fderiv_dz h, dz, Ext.pull_ι]; rfl

abbrev ubC : ℂ → S.X.pt Qc := S.ub ∘ ofComplex

@[simp] theorem ubC_coe (z : ℍ) : S.ubC (z : ℂ) = S.ub z := by simp [ubC]

theorem ubIso (z : ℍ) : HolIsoAt S.ubC (z : ℂ) :=
  (S.chart_ub _).iso.comp (chart_ofComplex z.im_pos).iso

theorem tests_ub (z : ℍ) : Tests ⊤ S.ubC (z : ℂ) :=
  ⟨(S.ubIso z).holAt.smoothAt, trivial⟩

section
variable {X : Type*} [TopologicalSpace X] [Plots X] {U V : Opens X}
    {α : Form X U} {β : Form X V}

theorem eqAt_iso {p : ℂ → X} {q : ℂ} (hp : HolIsoAt p q)
    (h : α.eval p q = β.eval p q) : α.EqAt β (p q) := by
  obtain ⟨e,he,rfl⟩ := hp.exists_chart
  rwa [Form.eqAt_chart e.symm (e.map_source he), e.left_inv he, e.symm_symm]

end

section
variable {S} {U V : Opens (S.X.pt Qc)}
    {α : Form _ U} {β : Form _ V}

/-- Local uniqueness from upstairs. -/
theorem eqAt_ub
    (h : ∀ z : ℍ, S.ub z ∈ U → S.ub z ∈ V → α.eval S.ubC z = β.eval S.ubC z)
    {b} (hu : b ∈ U) (hv : b ∈ V) : α.EqAt β b := by
  have aux : ∀ z : ℍ, S.ub z ∈ U → S.ub z ∈ V → α.EqAt β (S.ub z) := by
    intro z hz hz'
    rw [← S.ubC_coe z]
    exact eqAt_iso (S.ubIso z) (h z hz hz')
  by_cases hb : b ∈ Set.range S.ub
  · obtain ⟨z,rfl⟩ := hb
    exact aux z hu hv
  obtain ⟨γ,rfl⟩ := S.exists_center hb
  have hc := (S.chart_disk γ).iso
  refine eqAt_iso hc (tendsto_nhds_unique_of_eventuallyEq
    ((α.smoothAt_eval ⟨hc.holAt.smoothAt, hu⟩).continuousAt.tendsto.comp (S.q_limit γ))
    ((β.smoothAt_eval ⟨hc.holAt.smoothAt, hv⟩).continuousAt.tendsto.comp (S.q_limit γ)) ?_)
  filter_upwards [(S.ub_limit γ).eventually (U.isOpen.eventually_mem hu),
    (S.ub_limit γ).eventually (V.isOpen.eventually_mem hv)] with z hz hz'
  dsimp only [Function.comp_apply]
  apply Form.EqAt.eval
  rw [disk_q']
  exact aux _ hz hz'

end

theorem ext_ub {α β : Form (S.X.pt Qc)}
    (h : ∀ z : ℍ, α.eval S.ubC z = β.eval S.ubC z) :
    α = β :=
  Form.ext_of_eqAt fun _ hx => eqAt_ub (fun z _ _ => h z) hx hx

/-! ### Local existence -/

open ModularForm

section
variable (f : Forms M) (γ : SL(2,ℤ))

theorem widthOk : WidthOk (⇑f ∣[(2:ℤ)] γ) (S.width γ) := by
  have := S.neZero
  refine ⟨(of_gamma1 f).slash_SL γ, S.width_pos γ, ?_⟩
  rw [← SlashAction.slash_mul]
  exact (by
    simpa only [← SlashAction.slash_mul, inv_mul_cancel_right] using
      congrArg (· ∣[(2:ℤ)] γ) (invAt f _ (S.width_mem γ)))

/-- Primitive in disk coordinates. -/
def cuspPrim : ℂ → ℂ :=
  diskPrim (S.width γ) (⇑f ∣[(2:ℤ)] γ)

theorem cuspPrim_analytic : AnalyticOnNhd ℂ (S.cuspPrim f γ) (ball 0 1) :=
  (S.widthOk f γ).analytic

theorem cuspPrim_zero : S.cuspPrim f γ 0 = 0 := diskPrim_zero ..

theorem cuspPrim_q (z : ℍ) : S.cuspPrim f γ (S.q γ z) =
    ePrimitive f (γ • z) - symbol γ f := by
  have := S.neZero
  rw [(of_gamma1 f).move, add_sub_cancel_right, (S.widthOk f γ).primitive]
  rfl

def Represents {U : Opens (S.X.pt Qc)} (α : Form _ U) : Prop :=
  ∀ z : ℍ, S.ub z ∈ U → α.eval S.ubC z = (tau * f z) • dz

private theorem exists_rep {x : ℂ} (hx : x ∈ ball 0 1) :
    ∃ (U : Opens (S.X.pt Qc)) (_ : S.disk γ x ∈ U) (F : S.X.pt Qc → ℂ)
      (hF : HolOn F U),
      F ∘ S.disk γ =ᶠ[𝓝 x] S.cuspPrim f γ ∧
      S.Represents f (Form.d (Form.ofFun (U := U) F hF.smoothOn)) := by
  have := S.neZero
  obtain ⟨e,hx',he,he'⟩ :=
    (S.diskIso γ hx).exists_chart_subset (isOpen_ball.mem_nhds hx)
  let F := S.cuspPrim f γ ∘ e.symm
  have hF : HolOn F e.openTarget := fun b hb =>
    (holAt_iff.mpr (S.cuspPrim_analytic f γ _ (he' (e.map_target hb)))).comp (e.symm_regAt hb)
  refine ⟨e.openTarget, he ▸ e.map_source hx', F, hF, ?_, ?_⟩
  · rw [← he]
    exact (e.eventually_left_inv hx').mono fun _ h => congrArg (S.cuspPrim f γ) h
  intro z hz
  rw [Form.eval_d_ofFun ⟨(S.tests_ub z).smoothAt, by rwa [ubC_coe]⟩]
  apply fderiv_dz
  obtain ⟨w,hw⟩ := S.exists_q γ (he' (e.map_target hz))
    ((S.diskOpen γ (he' (e.map_target hz))).mp (by
      rw [← he, e.right_inv hz]
      exact Set.mem_range_self z))
  have h : S.ub z = S.ub (γ • w) := by rw [← S.disk_q', hw, ← he, e.right_inv hz]
  obtain ⟨δ,hδ,eδ⟩ := S.ub_eq_iff.mp h
  refine ((((of_gamma1 f).primitive.deriv z).add_const (symbol δ f)).sub_const
    (symbol γ f)).congr_of_eventuallyEq ?_
  have hct : Tendsto (fun t : ℂ => S.q γ (γ⁻¹ • δ • ofComplex t))
      (𝓝 (z : ℂ)) (𝓝 (S.q γ w)) := by
    have hc := (S.qIso γ _).holAt.continuousAt.comp
      ((chart_smul_SL γ⁻¹ _).continuousAt.comp
        ((chart_smul_SL δ _).continuousAt.comp (chart_ofComplex z.im_pos).continuousAt))
    simpa only [Function.comp_apply, ofComplex_apply, eδ, inv_smul_smul] using! hc.tendsto
  have hm : S.q γ w ∈ e.source := hw ▸ e.map_target hz
  filter_upwards [hct.eventually (e.eventually_left_inv hm)] with t ht
  rw [he, S.disk_q', smul_inv_smul, S.ub_gamma hδ] at ht
  dsimp only [F, ubC, Function.comp_apply]
  rw [ht, cuspPrim_q, smul_inv_smul, (of_gamma1 f).period (invAt f) hδ]

theorem Represents.eqAt {S} {f : Forms M}
    {U V : Opens ((S : CurveModel M).X.pt Qc)} {α : Form _ U} {β : Form _ V}
    (h : S.Represents f α) (g : S.Represents f β) {x} (hx : x ∈ U) (hx' : x ∈ V) :
    α.EqAt β x :=
  eqAt_ub (fun z hu hv => (h z hu).trans (g z hv).symm) hx hx'

private theorem exists_global :
    ∃ α : Form (S.X.pt Qc), ∀ z : ℍ, α.eval S.ubC z = (tau * f z) • dz := by
  have loc (b : S.X.pt Qc) : ∃ (U : Opens (S.X.pt Qc)) (α : Form _ U),
      b ∈ U ∧ S.Represents f α := by
    obtain ⟨δ,y,hy,rfl⟩ := S.exists_disk b
    obtain ⟨U,hb,_,_,_,h⟩ := S.exists_rep f δ hy
    exact ⟨U, _, hb, h⟩
  choose U a hU ha using loc
  obtain ⟨α,hα⟩ := Form.gluing (U := ⊤) a (fun x _ => ⟨x,hU x⟩)
    (fun i j _ _ => (ha i).eqAt (ha j))
  refine ⟨α, fun z => ?_⟩
  rw [← ha _ z (hU (S.ub z))]
  apply Form.EqAt.eval
  rw [S.ubC_coe]
  exact hα _ _ trivial (hU _)

end

/-- The compact differential attached to f. -/
@[no_expose] def df : Forms M →ₗ[ℂ] Form (S.X.pt Qc) where
  toFun f := (S.exists_global f).choose
  map_add' f g := S.ext_ub (fun z => by
    rw [Form.eval_add, (S.exists_global _).choose_spec, (S.exists_global _).choose_spec,
      (S.exists_global _).choose_spec, ← add_smul, ← mul_add]
    rfl)
  map_smul' c f := S.ext_ub (fun z => by
    rw [Form.eval_smul, (S.exists_global _).choose_spec, (S.exists_global _).choose_spec,
      smul_smul, RingHom.id_apply, mul_left_comm c]
    rfl)

variable (f : Forms M)

theorem df_eval (z : ℍ) :
    (S.df f).eval S.ubC z = (tau * f z) • dz :=
  (S.exists_global f).choose_spec z

theorem df_rep : S.Represents f (S.df f) := fun z _ => S.df_eval f z

/-- Local primitives in disk charts. -/
theorem df_local (γ : SL(2,ℤ)) {x : ℂ} (hx : x ∈ ball 0 1) :
    ∃ (U : Opens (S.X.pt Qc)) (_ : S.disk γ x ∈ U) (F : S.X.pt Qc → ℂ)
      (hF : HolOn F U),
      F ∘ S.disk γ =ᶠ[𝓝 x] S.cuspPrim f γ ∧
      ∀ y ∈ U, (S.df f).EqAt (Form.d (Form.ofFun (U := U) F hF.smoothOn)) y := by
  obtain ⟨U,h,F,hF,e,h'⟩ := S.exists_rep f γ hx
  exact ⟨U,h,F,hF,e, fun _ hu => (S.df_rep f).eqAt h' trivial hu⟩

theorem df_disk (γ : SL(2,ℤ)) {x : ℂ} (hx : x ∈ ball 0 1) :
    (S.df f).eval (S.disk γ) x = Ext.ι (fderiv ℝ (S.cuspPrim f γ) x) := by
  obtain ⟨U,h,F,hF,e,h'⟩ := S.df_local f γ hx
  rw [(h' _ h).eval, Form.eval_d_ofFun ⟨(S.diskIso γ hx).holAt.smoothAt, h⟩, e.fderiv_eq]

theorem df_closed : Form.d (S.df f) = 0 := by
  apply Form.ext_of_eqAt
  intro b _
  obtain ⟨γ,x,hx,rfl⟩ := S.exists_disk b
  obtain ⟨U,h,F,hF,_,h'⟩ := S.df_local f γ hx
  have hd := Form.eqAt_d ((U.isOpen.eventually_mem h).mono h') trivial h
  rw [Form.d_d] at hd
  exact hd.trans Form.eqAt_zero

theorem df_deg : (S.df f).HasDeg 1 := by
  apply Form.ext_of_eqAt
  intro b _
  obtain ⟨γ,x,hx,rfl⟩ := S.exists_disk b
  obtain ⟨U,h,F,hF,_,h'⟩ := S.df_local f γ hx
  refine ((h' _ h).scale _).trans ?_
  rw [(Form.hasDeg_ofFun hF.smoothOn).d]
  exact ((h' _ h).symm).smul _

/-! ### Changes of parameter -/

theorem eval_slash {α : Form (S.X.pt Qc)} {h : ℍ → ℂ}
    (hh : ∀ z : ℍ, α.eval S.ubC z = (tau * h z) • dz)
    {A : G} (hA : 0 < A.det.val) (z : ℍ) :
    α.eval (fun t => S.ub (toReal A • ofComplex t)) z =
      (tau * (h ∣[(2:ℤ)] A) z) • dz := by
  let g : ℂ → ℂ := fun t => ↑(toReal A • ofComplex t)
  have e : g z = ↑(toReal A • z) := by simp [g]
  have hg : SmoothAt g (z : ℂ) :=
    regAt_upper_coe.comp ((regAt_smul_GL (toReal_pos hA) _).comp (regAt_ofComplex z.im_pos))
  rw [show (fun t => S.ub (toReal A • ofComplex t)) = S.ubC ∘ g from
      funext fun _ => (S.ubC_coe _).symm,
    α.eval_comp (by rw [e]; exact S.tests_ub _) hg, e, hh, map_smul,
    pull_dz (Modular.deriv_smul hA _), smul_smul, slash_jac hA, mul_assoc]

theorem eval_slash_SL {α : Form (S.X.pt Qc)} {h : ℍ → ℂ}
    (hh : ∀ z : ℍ, α.eval S.ubC z = (tau * h z) • dz)
    (γ : SL(2,ℤ)) (z : ℍ) :
    α.eval (fun t => S.ub (γ • ofComplex t)) z =
      (tau * (h ∣[(2:ℤ)] γ) z) • dz := by
  simpa only [qsl_smul, slash_qsl] using S.eval_slash hh (pos_qsl γ) z

theorem df_pointUnif (z : ℍ) :
    (S.df f).eval (pointUnif S ∘ ofComplex) z = (tau * fricke M f z) • dz :=
  S.eval_slash (S.df_eval f) (pos_W (lt_of_lt_of_le (by decide) S.hM)) z

theorem df_diamond (g : CongruenceSubgroup.Gamma0 M)
    (hg : ⇑f ∣[(2:ℤ)] g.val = f)
    (h : ∀ x : S.X.pt Qc, SmoothAt (S.diamondX g).pt x) :
    Form.pullGlobal (S.diamondX g).pt h (S.df f) = S.df f := by
  apply S.ext_ub
  intro z
  rw [Form.eval_pullGlobal (S.tests_ub z).smoothAt,
    show (S.diamondX g).pt ∘ S.ubC = fun t => S.ub (g.val • ofComplex t) from
      funext fun _ => S.diamondX_ub g _,
    S.eval_slash_SL (S.df_eval f), hg, df_eval]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
