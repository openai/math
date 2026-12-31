module

public import OAI.NumberTheory.Langlands.HilbRep.FlowLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Frequency operator (P2 fc:flow:domain)

For the strong derivative, we integrate the expected derivative and test on all
summands. This avoids an estimate on the difference quotient.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep.PureSpectrum

open Analysis.Langlands

open Complex _root_.MeasureTheory
open scoped InnerProductSpace LinearPMap

variable {V : HilbRep (Multiplicative ℝ)} {w : ℝ} (h : V.PureSpectrum w)

/-- Coordinates in the spectral sum. -/
@[expose] def coord : V ≃ₗᵢ[ℂ] lp (fun t => V.lineSpace w t) 2 := h.sum.linearIsometryEquiv

@[expose] def component (t : ℝ) : V →L[ℂ] V.lineSpace w t :=
  lp.evalCLM ℂ _ _ t ∘L h.coord.toContinuousLinearEquiv.toContinuousLinearMap

lemma component_apply (t : ℝ) (x : V) : h.component t x = h.coord x t := rfl

lemma component_ext {x y : V} (he : ∀ t, h.component t x = h.component t y) : x = y :=
  h.coord.injective (Subtype.ext (funext he))

lemma coord_coe (t) (u : V.lineSpace w t) :
    h.coord u = lp.single 2 t u := by
  apply h.coord.symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (h.sum.linearIsometryEquiv_symm_apply_single u).symm

lemma component_coe_ne {s t : ℝ} (hne : t ≠ s) (u : V.lineSpace w s) :
    h.component t u = 0 := by
  rw [component_apply, coord_coe, lp.single_apply_ne _ _ _ hne]

lemma hasSum (x : V) : HasSum (fun t => (h.component t x : V)) x := by
  simpa only [component_apply, coord, LinearIsometryEquiv.symm_apply_apply] using!
    h.sum.hasSum_linearIsometryEquiv_symm (h.coord x)

include h

lemma clm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : V →L[ℂ] E}
    (he : ∀ t (u : V.lineSpace w t), f u = g u) (x : V) : f x = g x := by
  apply (f.hasSum (h.hasSum x)).unique
  simpa only [he] using g.hasSum (h.hasSum x)

lemma component_ρ (t : ℝ) (z : Multiplicative ℝ) (x : V) :
    h.component t (V.ρ z x) = timeExp (w + I * t) z • h.component t x := by
  refine h.clm_ext (f := (h.component t) ∘L (V.ρ z))
    (g := timeExp (w + I * t) z • h.component t) ?_ x
  intro s u
  rw [ContinuousLinearMap.comp_apply, V.mem_exponent.mp u.2, map_smul, smul_apply]
  obtain rfl | he := eq_or_ne t s
  · rfl
  · rw [h.component_coe_ne he, smul_zero, smul_zero]

/-- The maximal domain. -/
def dom : Submodule ℂ V where
  carrier := {x | ∃ y, ∀ t, h.component t y = (t : ℂ) • h.component t x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by simp [hy, hz]⟩
  smul_mem' := by
    rintro c _ ⟨y, hy⟩
    exact ⟨c • y, by simp [hy, smul_comm c]⟩

lemma exists_image (x : h.dom) :
    ∃ y, ∀ t, h.component t y = (t : ℂ) • h.component t x := x.2

private def im (x : h.dom) : V := (h.exists_image x).choose

private lemma component_im (x : h.dom) (t) :
    h.component t (h.im x) = (t : ℂ) • h.component t x := (h.exists_image x).choose_spec t

/-- Frequency operator. -/
def D : V →ₗ.[ℂ] V where
  domain := h.dom
  toFun := {
    toFun := h.im
    map_add' := by
      intro x y
      exact h.component_ext fun t => by simp [component_im]
    map_smul' := by
      intro c x
      exact h.component_ext fun t => by simp [component_im, smul_comm c]
  }

lemma component_D (x : h.D.domain) (t) :
    h.component t (h.D x) = (t : ℂ) • h.component t x := h.component_im x t

lemma domain (x : V) :
    x ∈ h.D.domain ↔ Summable fun t => t^2 * ‖h.coord x t‖^2 := by
  suffices x ∈ h.D.domain ↔ Memℓp (fun t : ℝ => (t : ℂ) • h.coord x t) 2 by
    rw [this, memℓp_gen_iff (by norm_num)]
    simp [norm_smul, mul_pow]
  constructor
  · rintro ⟨y, hy⟩
    have hfun : _ = (fun t : ℝ => (t : ℂ) • h.coord x t) :=
      show (h.coord y).1 = _ from funext hy
    rw [← hfun]
    exact lp.memℓp _
  · intro hx
    exact ⟨h.coord.symm ⟨_, hx⟩, fun t => by rw [component_apply,
      LinearIsometryEquiv.apply_symm_apply]; rfl⟩

private lemma component_coe_mul (t) (u : V.lineSpace w t) (s) :
    h.component s ((t : ℂ) • (u : V)) = (s : ℂ) • h.component s u := by
  rw [map_smul]
  rcases eq_or_ne s t with rfl | hne
  · rfl
  · rw [h.component_coe_ne hne, smul_zero, smul_zero]

lemma mem_domain (t) (u : V.lineSpace w t) : (u : V) ∈ h.D.domain :=
  ⟨_, h.component_coe_mul t u⟩

lemma D_coe (t) (u : V.lineSpace w t) :
    h.D ⟨u, h.mem_domain t u⟩ = (t : ℂ) • (u : V) :=
  h.component_ext fun s => (h.component_D _ _).trans (h.component_coe_mul t u s).symm

lemma dense_domain : Dense (h.D.domain : Set V) := by
  intro x
  exact mem_closure_of_tendsto (h.hasSum x) (Filter.Eventually.of_forall fun s =>
    h.D.domain.sum_mem (fun t _ => h.mem_domain t _))

lemma inner (x y : V) :
    ⟪x, y⟫_ℂ = ∑' t, ⟪h.component t x, h.component t y⟫_ℂ := by
  rw [← h.coord.inner_map_map, lp.inner_eq_tsum]; rfl

lemma symmetric : h.D.IsFormalAdjoint h.D := by
  intro x y
  rw [h.inner, h.inner x]
  simp_rw [component_D, inner_smul_left, inner_smul_right, conj_ofReal]

lemma inner_right (x : V) (t) (u : V.lineSpace w t) :
    ⟪x, (u : V)⟫_ℂ = ⟪h.component t x, u⟫_ℂ := by
  rw [← h.coord.inner_map_map, coord_coe, lp.inner_single_right, component_apply]

lemma component_adj (x : h.D†.domain) (t) :
    h.component t (h.D† x) = (t : ℂ) • h.component t x := by
  apply ext_inner_right ℂ
  intro u
  rw [← inner_right, inner_smul_left, conj_ofReal, ← inner_right, ← inner_smul_right,
      ← h.D_coe]
  exact LinearPMap.adjoint_isFormalAdjoint h.dense_domain x ⟨u, h.mem_domain t u⟩

lemma selfAdjoint : IsSelfAdjoint h.D := by
  change h.D† = h.D
  symm
  have hs := h.symmetric.le_adjoint h.dense_domain
  exact LinearPMap.eq_of_le_of_domain_eq hs
    (le_antisymm hs.1 (fun x hx => ⟨_, h.component_adj ⟨x, hx⟩⟩))

lemma deriv_component (t : ℝ) (x : V) (s : ℝ) :
    HasDerivAt (fun u => h.component t (V.ρ (.ofAdd u) x))
      (timeExp (w + I * t) (.ofAdd s) • ((w : ℂ) + I * t) • h.component t x) s := by
  simpa [component_ρ, timeExp_apply, mul_smul] using
    (((hasDerivAt_id' s).ofReal_comp.const_mul ((w : ℂ) + I * t)).cexp.smul_const (h.component t x))

lemma deriv_iff_component (x y : V) :
    HasDerivAt (fun s : ℝ => V.ρ (.ofAdd s) x) y 0 ↔
      ∀ t, h.component t y = ((w : ℂ) + I * t) • h.component t x := by
  constructor
  · intro hd t
    have hd' := (((h.component t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ hd).unique
      (h.deriv_component t x 0)
    simpa using hd'
  · intro he
    let g (s : ℝ) := V.ρ (.ofAdd s) y
    have hg : Continuous g := (V.continuous_ρ y).comp (by fun_prop)
    have hi (u : ℝ) : (∫ s in (0:ℝ)..u, g s) = V.ρ (.ofAdd u) x - V.ρ (.ofAdd 0) x := by
      apply h.component_ext
      intro t
      rw [map_sub, ← ContinuousLinearMap.intervalIntegral_comp_comm _
        (hg.intervalIntegrable _ _)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => h.component t (V.ρ (.ofAdd s) x)) ?_
        (((h.component t).continuous.comp hg).intervalIntegrable _ _)
      intro s _
      have hv : h.component t (g s) = timeExp (w + I * t) (.ofAdd s) •
          ((w : ℂ) + I * t) • h.component t x := by rw [← he, ← component_ρ]
      rw [hv]
      exact h.deriv_component t x s
    have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have h0 : g 0 = y := by simp [g]
    simp_rw [h0, hi] at hd
    simpa only [sub_add_cancel] using hd.add_const (V.ρ (.ofAdd 0) x)

lemma deriv_iff (x y : V) :
    HasDerivAt (fun s : ℝ => V.ρ (.ofAdd s) x) y 0 ↔
      ∃ hx : x ∈ h.D.domain, y = (w : ℂ) • x + I • h.D ⟨x, hx⟩ := by
  have he (hx : x ∈ h.D.domain) (t : ℝ) :
      h.component t ((w : ℂ) • x + I • h.D ⟨x, hx⟩) =
        ((w : ℂ) + I * t) • h.component t x := by
    rw [map_add, map_smul, map_smul, component_D, add_smul, mul_smul]
  rw [h.deriv_iff_component]
  constructor
  · intro hd
    have hx : x ∈ h.D.domain := by
      refine ⟨I⁻¹ • (y - (w : ℂ) • x), fun t => ?_⟩
      rw [map_smul, map_sub, hd, add_smul, map_smul, add_sub_cancel_left, mul_smul,
          inv_smul_smul₀ I_ne_zero]
    exact ⟨hx, h.component_ext fun t => (hd t).trans (he hx t).symm⟩
  · rintro ⟨hx, rfl⟩
    exact he hx

/-- P2 fc:flow:domain. -/
theorem hasGenerator : h.HasGenerator :=
  ⟨h.D, h.selfAdjoint, h.domain, h.component_D, h.deriv_iff⟩

end OAI.NumberTheory.Langlands.HilbRep.PureSpectrum
