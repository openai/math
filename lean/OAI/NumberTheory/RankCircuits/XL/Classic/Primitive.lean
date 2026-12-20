module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Tone
import Mathlib.Analysis.Complex.HasPrimitives

/-! Analytic primitives for cusp forms, based at infinity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology
open scoped Manifold

namespace Tone

def Primit (f : Tone) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f.val z) (z : ℂ)

def Based (f : Tone) (F : ℍ → ℂ) : Prop :=
  Primit f F ∧ Tendsto F atImInfty (𝓝 0)

variable {f : Tone}

variable {F F' : ℍ → ℂ}

theorem Primit.const (hf : Primit f F) (hf' : Primit f F') : ∃ a, ∀ z, F z = a + F' z := by
  have d {z} (h : z ∈ upperHalfPlaneSet) : HasDerivAt ((F - F') ∘ ofComplex) 0 z := by
    have d := (hf ⟨z,h⟩).sub (hf' ⟨z,h⟩)
    rw [sub_self] at d
    exact d
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz => (d hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (d hz).deriv)
  refine ⟨a, fun z => sub_eq_iff_eq_add.mp ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply, Pi.sub_apply] using ha z z.im_pos

theorem Based.unique (hf : Based f F) (hf' : Based f F') : F = F' := by
  obtain ⟨a, ha⟩ := hf.1.const hf'.1
  have h := tendsto_nhds_unique (hf.2.congr ha) (hf'.2.const_add a)
  rw [add_zero] at h
  funext z; rw [ha, ← h, zero_add]

open Function

theorem Cusp.based (hf : f.Cusp) : ∃ F, Based f F := by
  obtain ⟨h, hh, hp⟩ : ∃ h : ℝ, 0 < h ∧ Periodic (f.val ∘ ofComplex) (h : ℂ) := by
    obtain ⟨N,hN,hi⟩ := f.level
    refine ⟨N, Nat.cast_pos.mpr (NeZero.pos N),
      SlashInvariantFormClass.periodic_comp_ofComplex (f.form hi) ?_⟩
    rw [strictPeriods_Gamma]; exact AddSubgroup.mem_zmultiples _
  have d := differentiableOn_cuspFunction_ball hh hp f.tuned.holo hf.infty.isBoundedAtImInfty
  obtain ⟨g, hg0, hg⟩ := ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ zero_lt_one)).mpr
    d).isExactOn_ball.with_val_at 0 0
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by unfold c; simp [hh.ne', Real.pi_ne_zero]
  refine ⟨fun z => g (Periodic.qParam h z) / c, ?_, ?_⟩
  · intro z
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using Periodic.norm_qParam_lt_one hh z.im_pos
    have q' : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa only [Periodic.qParam, mul_one] using!
        (((hasDerivAt_id' (z : ℂ)).const_mul (2 * Real.pi * Complex.I)).div_const (h:ℂ)).cexp
    have hz := ((hg _ hm).comp (z : ℂ) q').div_const c
    have hq : Periodic.qParam h z ≠ 0 := Complex.exp_ne_zero _
    rw [dslope_of_ne _ hq, slope_def_field, hf.infty.cuspFunction_apply_zero hh,
      eq_cuspFunction z hh.ne' hp, sub_zero, sub_zero, ← mul_assoc, div_mul_cancel₀ _ hq,
      mul_div_cancel_right₀ _ hc] at hz
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw]
  · have hlim := ((hg 0 (by simp)).continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty hh)).div_const c
    rw [hg0, zero_div] at hlim
    exact hlim

open scoped Classical in
def prim (f : Tone) : ℍ → ℂ := if h : f.Cusp then h.based.choose else 0

namespace Cusp

theorem prim_spec (hf : f.Cusp) : Based f f.prim := by
  rw [prim, dite_eq_left hf]; exact hf.based.choose_spec

theorem prim_add {g : Tone} (hf : f.Cusp) (hg : g.Cusp) :
    (f+g).prim = f.prim + g.prim :=
  (hf.add hg).prim_spec.unique ⟨fun z => (hf.prim_spec.1 z).add (hg.prim_spec.1 z),
    by simpa only [add_zero] using! hf.prim_spec.2.add hg.prim_spec.2⟩

theorem prim_smul (hf : f.Cusp) (c : ℂ) :
    (c • f).prim = c • f.prim :=
  (hf.smul c).prim_spec.unique ⟨fun z => (hf.prim_spec.1 z).const_mul c,
    by simpa only [smul_zero] using! hf.prim_spec.2.const_smul c⟩

end Cusp
end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
