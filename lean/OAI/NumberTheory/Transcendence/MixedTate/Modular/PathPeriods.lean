module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Boundary
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Differential
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp

/-!
# Compactly supported modular periods

The symbol is realized as a period of the cusp differential in
cohomology relative to the boundary.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry UpperHalfPlane Filter Topology TopologicalSpace Metric
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open Analytic Betti Modular Form Cell

variable {M : ℕ} (S : CurveModel M)

abbrev pairCell := pair S.bd

abbrev H := S.pairCell.HB Qc ℂ 1

abbrev forget : S.H →ₗ[ℂ] (single S.X).HB Qc ℂ 1 :=
  pullB Qc ℂ 1 (inCone (singleMap S.bd))

local notation "b" => S.bd.an Qc
local notation "hb" => Geo.smoothAtAn Qc S.bd

attribute [local irreducible] Cell.coh Cx.Hom.H

theorem pull_bd {α : Form (S.X.pt Qc)} (h : α.HasDeg 1) :
    pullGlobal b hb α = d 0 := by
  rw [map_zero]
  apply Form.ext
  intro n p t hp
  have e : b ∘ p =ᶠ[𝓝 t] fun _ => b (p t) := by
    filter_upwards [hp.smoothAt.continuousAt.eventually
      ((isOpen_discrete ({p t} : Set _)).eventually_mem rfl)] with y hy
    exact congrArg b hy
  rw [eval_pullGlobal hp.smoothAt, α.eval_congr e, eval_const,
    h.value_eq_zero one_ne_zero, map_zero, eval_zero]

/-- Read a relative class on smooth simplices. -/
def readSmooth : S.H →ₗ[ℂ] (relSmoothCochain ℂ b hb).H 1 :=
  { (relRestrictSmooth ℂ b hb).H 1 with
    map_smul' := (relRestrictSmooth_linear  b hb ℂ).H_smul } ∘ₗ
    (pairB Qc ℂ 1 S.bd).toLinearMap

theorem bijective_readSmooth : Function.Bijective S.readSmooth := by
  have X_an := drGood_an (Y := S.X) (algebraMap ℚ ℂ)
  have BD_an := drGood_an (Y := S.BD) (algebraMap ℚ ℂ)
  have : MetrizableSpace (SFT.pt S.X Qc) := X_an.2
  have : MetrizableSpace (SFT.pt S.BD Qc) := BD_an.2
  have : CManifold (SFT.pt S.X Qc) := X_an.1
  have : CManifold (SFT.pt S.BD Qc) := BD_an.1
  exact (qiso_relRestrictSmooth ℂ b hb 1).comp (pairB Qc ℂ 1 S.bd).bijective

/-- Cusp class in relative cohomology. -/
def cuspClass : Forms M →ₗ[ℂ] S.H :=
  (LinearEquiv.ofBijective _ S.bijective_readSmooth).symm.toLinearMap ∘ₗ
    { toFun := fun f => relIntegralClass b hb 1 (S.df f) 0
      map_add' f g := by
        simpa only [map_add,add_zero] using relIntegralClass_add 1
          (S.df_closed f) (S.pull_bd (S.df_deg f)) (S.df_closed g) (S.pull_bd (S.df_deg g))
      map_smul' c f := by
        simpa only [map_smul,smul_zero,RingHom.id_apply] using relIntegralClass_smul 1
          (S.df_closed f) (S.pull_bd (S.df_deg f)) c }

theorem read_cuspClass (f : Forms M) :
    S.readSmooth (S.cuspClass f) = relIntegralClass b hb 1 (S.df f) 0 :=
  (LinearEquiv.ofBijective _ S.bijective_readSmooth).apply_symm_apply _

attribute [irreducible] cuspClass

/-! ### Paths and evaluations -/

variable (γ : SL(2,ℤ))

private def seg : ℝ →L[ℝ] ℂ :=
  .toSpanSingleton ℝ (S.q γ (γ⁻¹ • I))

private theorem seg_mem {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    S.seg γ t ∈ ball 0 1 := by
  change t • S.q γ _ ∈ _
  rw [mem_ball_zero_iff,norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
    (mem_ball_zero_iff.mp (S.q_mem _ _))

private theorem smooth_seg :
    SmoothOn (S.disk γ ∘ S.seg γ) (Set.Icc 0 1) :=
  fun _ ht => (S.diskIso γ (S.seg_mem γ ht)).holAt.smoothAt.comp (smoothAt_clm _)

@[no_expose] def branch : Path (b (S.cusp γ)) (S.ub I) where
  toFun t := S.disk γ (S.seg γ t)
  continuous_toFun := (S.smooth_seg γ).continuousOn.domRestrict
  source' := by rw [show ((0:unitInterval):ℝ) = 0 from rfl, map_zero, bd_cusp]
  target' := by
    rw [show ((1:unitInterval):ℝ) = 1 from rfl, show S.seg γ 1 = _ from one_smul ℝ _,
      disk_q', smul_inv_smul]

private theorem pathEval_branch (f : Forms M) {c : (cochain ℂ (S.X.pt Qc)).E 1}
    (e : (restrictSmooth ℂ _).f 1 c = integralCochain 1 (S.df f)) :
    pathEval (S.branch γ) c = ePrimitive f I - symbol γ f := by
  rw [pathEval_of_integral e _ (S.smooth_seg γ) (fun _ => rfl)]
  let F := S.cuspPrim f γ ∘ S.seg γ
  have hF (t : ℝ) (ht : t ∈ Set.uIcc 0 1) : AnalyticAt ℝ F t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((S.cuspPrim_analytic f γ _ (S.seg_mem γ ht)).restrictScalars).comp
      ((S.seg γ).analyticAt _)
  calc
    _ = ∫ t in (0:ℝ)..1, deriv F t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h := S.seg_mem γ ht
      beta_reduce
      rw [(S.df f).eval_comp ⟨(S.diskIso γ h).holAt.smoothAt,trivial⟩ (smoothAt_clm _),
        df_disk _ _ _ h, Ext.pull_ι, Ext.eval_ι]
      unfold F
      rw [deriv, fderiv_comp _
        ((S.cuspPrim_analytic f γ _ h).differentiableAt.restrictScalars ℝ)
        (S.seg γ).differentiableAt]
    _ = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => (hF t ht).differentiableAt.hasDerivAt)
        (ContinuousOn.intervalIntegrable (fun _ ht =>
          (hF _ ht).deriv.continuousAt.continuousWithinAt))
    _ = _ := by
      dsimp only [F, Function.comp_apply]
      rw [show S.seg γ 1 = _ from one_smul ℝ _, cuspPrim_q, smul_inv_smul,
        map_zero, cuspPrim_zero, sub_zero]

def cuspPath : Path (b (S.cusp 1)) (b (S.cusp γ)) :=
  (S.branch 1).trans (S.branch γ).symm

/-- Relative evaluation from the infinity cusp to the γ cusp. -/
def symTest : S.H →ₗ[ℂ] ℂ :=
  { relValue b (S.cuspPath γ) with map_smul' := fun _ _ => relValue_smul .. } ∘ₗ
    (pairB Qc ℂ 1 S.bd).toLinearMap

theorem symTest_post (φ : ℂ →+ ℂ) (x : S.H) :
    S.symTest γ (S.pairCell.postS (SFT.anFunctor Qc) 1 φ x) =
      φ (S.symTest γ x) := by
  change relValue _ _ (pairS (SFT.anFunctor Qc) ℂ 1 S.bd (S.pairCell.postS _ _ φ x)) = _
  erw [pairS_postS, relValue_post]
  rfl

theorem symTest_cuspClass (f : Forms M) :
    S.symTest γ (S.cuspClass f) = symbol γ f := by
  obtain ⟨c,hc,ec,e₁,e₂⟩ := exists_relIntegral_rep
    (a := pairB Qc ℂ 1 S.bd (S.cuspClass f))
    (S.df_closed f) (S.pull_bd (S.df_deg f)) (S.read_cuspClass f)
  change (restrictSmooth ℂ _).f 0 (relCorrection b c) = integralCochain 0 0 at e₂
  change relValue b (S.cuspPath γ) (pairB _ _ _ _ _) = _
  have h₁ := (rel_cycle_one_iff.mp hc).1
  rw [← ec, relValue_cl _ hc, evalZero_of_integral e₂, evalZero_of_integral e₂,
    value_zero, value_zero, cuspPath, pathEval_trans h₁, pathEval_symm h₁,
    S.pathEval_branch _ f e₁, S.pathEval_branch _ f e₁, symbol_one]
  abel

open Cx.fiber

private theorem ker_forget {x : S.H} (h : S.forget x = 0) :
    ∃ c, δ (pull ℂ b) (show (0:ℤ)+1=1 from rfl) c = pairB Qc ℂ 1 S.bd x := by
  apply ((les _).left _ _).mp
  change πH ℂ b 1 _ = 0
  unfold forget at h
  rw [πH_pairB, h, map_zero]

variable {γ}

theorem symTest_loop (hγ : γ ∈ CongruenceSubgroup.Gamma1 M)
    {x : S.H} (h : S.forget x = 0) :
    S.symTest γ x = 0 := by
  obtain ⟨c,hc⟩ := S.ker_forget h
  change relValue b (S.cuspPath γ) (pairB _ _ _ _ _) = _
  rw [← hc, relValue_δ, S.cusp_eq hγ, sub_self]

theorem symTest_detect {x : S.H} (h : S.forget x = 0) (g : ∀ γ, S.symTest γ x = 0) :
    x = 0 := by
  obtain ⟨c,hc⟩ := S.ker_forget h
  apply (pairB Qc ℂ 1 S.bd).injective
  rw [map_zero, ← hc, (les _).right]
  have e (d) : Betti.value d c = Betti.value (S.cusp 1) c := by
    obtain ⟨γ,rfl⟩ := S.surjective_cusp d
    rw [← sub_eq_zero, ← relValue_δ b (S.cuspPath γ), hc]
    exact g γ
  exact exists_pull_value b c (fun x y _ => (e x).trans (e y).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
