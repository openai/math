module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.DissectionTransfer
import OAI.NumberTheory.Transcendence.Shared.SL2
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Extending smooth diffeomorphism germs

For *Arithmetic estimates* C (MeshCosts, primitive-energy arguments). Extension by local constancy
in a connected family of germs. Related prior: Arcs.Gap.Split (compact perturbations
bijective), Arcs.Surface.Perturb (similar Mathlib uses), OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Surface.Push
(homeomorphisms moving points). Uses Shared.SL2 for connectedness.

Even short patterns like half-radius bump and determinant via basis
follow Mathlib idioms; compare in particular
Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension
and Mathlib/LinearAlgebra/Complex/Determinant.
Fine to regard those lines as modified adaptations; notices for those sources:

Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel

Copyright (c) 2022 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff NNReal

namespace Germ

variable {U : Set ℂ} {z : ℂ}

/-- Equivalence of germs at `z`, up to postcomposition by a diffeomorphism
fixing the complement of `U`. -/
def Related (U : Set ℂ) (z : ℂ) (f g : ℂ → ℂ) : Prop :=
  ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    EqOn e id Uᶜ ∧ e ∘ f =ᶠ[𝓝 z] g

variable {f g h : ℂ → ℂ}

lemma Related.refl : Related U z f f :=
  ⟨.refl _, contDiff_id, contDiff_id, (fun _ _ => rfl), .rfl⟩

lemma Related.symm (r : Related U z f g) : Related U z g f := by
  obtain ⟨e, he, he', hs, hg⟩ := r
  refine ⟨e.symm, he', he, fun x hx => e.injective ?_, ?_⟩
  · exact (e.apply_symm_apply x).trans (hs hx).symm
  filter_upwards [hg] with w hw
  rw [Function.comp_apply, ← hw, Function.comp_apply, e.symm_apply_apply]

lemma Related.trans (r : Related U z f g) (s : Related U z g h) : Related U z f h := by
  obtain ⟨e, he, he', hs, hg⟩ := r
  obtain ⟨d, hd, hd', ht, hh⟩ := s
  exact ⟨e.trans d, hd.comp he, he'.comp hd', fun _ hx => (congrArg d (hs hx)).trans (ht hx),
    (hg.fun_comp d).trans hh⟩

/-- Relate via small perturbations. -/
lemma related_small {b : ℂ → ℂ} {c : ℝ≥0}
    (sm : ContDiff ℝ ∞ b) (zero : ∀ y ∉ U, b y = 0)
    (lip : LipschitzWith c b) (hc : c < 1)
    (eq : (fun x => f x + b (f x)) =ᶠ[𝓝 z] g) :
    Related U z f g := by
  have ha : ApproximatesLinearOn (id + b)
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ c := by
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
    change LipschitzOnWith c (id + b - id) univ
    simpa using lip
  let e := ha.toHomeomorph _ (.inr (by simpa using hc))
  have se : ContDiff ℝ ∞ e := contDiff_id.add sm
  refine ⟨e, se, ?_, fun y hy => ?_, eq⟩
  · let L (y) := ContinuousLinearEquiv.ofUnit (Units.add 1 (fderiv ℝ b y) (by
      apply (norm_fderiv_le_of_lipschitz ℝ lip).trans_lt
      simpa using (NNReal.coe_lt_coe.mpr hc)))
    exact e.contDiff_symm (f₀' := L)
      (fun y => (hasFDerivAt_id _).add (sm.differentiable (by simp) y).hasFDerivAt) se
  change y + b y = y
  rw [zero y hy, add_zero]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- Change parameter slightly in a linear family `F`; germs stay related. -/
lemma related_nhds {F : ℂ → P →L[ℝ] ℂ} (hF : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ F x)
    (hz : U ∈ 𝓝 (F z p))
    (hd : 0 < (fderiv ℝ (fun x => F x p) z).det) :
    ∀ᶠ q in 𝓝 p, Related U z (fun x => F x p) (fun x => F x q) := by
  have hp : Signed 1 (fun x => F x p) z :=
    ⟨hF.self_of_nhds.clm_apply contDiffAt_const, by simpa⟩
  obtain ⟨e, he, hz'⟩ := hp.chart
  rw [← he] at hp ⊢
  have pos : ∀ᶠ x in 𝓝 z, 0 < (fderiv ℝ e x).det :=
    (hp.smooth.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.continuous_det.continuousAt.eventually (lt_mem_nhds (by rwa [he])))
  -- V₀ = F ∘ inverse germ
  let V₀ := F ∘ e.symm
  have H : ∀ᶠ y in 𝓝 (e z), y ∈ U ∧ ContDiffAt ℝ ∞ V₀ y := by
    have t := e.map_source hz'
    have t' : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
      simpa only [e.left_inv hz'] using (e.symm.continuousAt t).tendsto
    have : U ∈ 𝓝 (e z) := by rwa [he]
    filter_upwards [this, e.open_target.mem_nhds t, t'.eventually hF, t'.eventually pos]
      with y hy hy' hF' pos'
    have s : Signed 1 e (e.symm y) :=
      ⟨by nth_rw 1 [he]; exact hF'.clm_apply contDiffAt_const, by simpa⟩
    exact ⟨hy, hF'.comp y (s.symm hy').smooth⟩
  -- multiply bump for global Lipschitz
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp H
  let b : ContDiffBump (e z) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let V := fun y => b y • V₀ y
  have hb (y : ℂ) (hy : y ∈ tsupport b) := hr' (show y ∈ Metric.closedBall (e z) r from
    b.tsupport_eq ▸ hy)
  have sm : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.mpr fun y => by
    by_cases hy : y ∈ tsupport b
    · exact b.contDiff.contDiffAt.smul (hb y hy).2
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with a ha
    dsimp only [V]
    rw [ha, Pi.zero_apply]
    exact zero_smul ℝ (V₀ a)
  have vc : HasCompactSupport V := b.hasCompactSupport.smul_right (f' := V₀)
  obtain ⟨C, lip⟩ := sm.lipschitzWith_of_hasCompactSupport vc (by simp)
  -- perturb by V evaluated at q-p
  let eval : P →L[ℝ] (P →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ
  have : Continuous fun q => ‖eval (q - p)‖₊ * C := by fun_prop
  filter_upwards [this.continuousAt.eventually (gt_mem_nhds (show ‖eval (p - p)‖₊ * C < 1 by
    rw [sub_self, map_zero, show ‖(0 : (P →L[ℝ] ℂ) →L[ℝ] ℂ)‖₊ = 0 from
        @nnnorm_zero ((P →L[ℝ] ℂ) →L[ℝ] ℂ) _,
      zero_mul]; exact zero_lt_one))] with q hq
  refine related_small (sm.continuousLinearMap_comp (eval (q - p))) ?_
    ((eval (q - p)).lipschitzWith.comp lip) hq ?_
  · intro y hy
    have : y ∉ tsupport b := fun h => hy (hb y h).1
    simp [V, (notMem_tsupport_iff_eventuallyEq.mp this).eq_of_nhds]
  filter_upwards [(e.continuousAt hz').eventually b.eventuallyEq_one,
    e.eventually_left_inverse hz']
    with x h1 h2
  change e x + V (e x) (q - p) = _
  simp only [V, h1, Pi.one_apply, one_smul, V₀, Function.comp_apply, h2, map_sub]
  rw [he]
  abel

lemma related_conn {F : ℂ → P →L[ℝ] ℂ} (hF : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ F x)
    {s : Set P} (hs : IsPreconnected s)
    (good : ∀ r ∈ s, U ∈ 𝓝 (F z r) ∧ 0 < (fderiv ℝ (fun x => F x r) z).det)
    {q} (hp : p ∈ s) (hq : q ∈ s) :
    Related U z (fun x => F x p) (fun x => F x q) := by
  have := isPreconnected_iff_preconnectedSpace.mp hs
  have : IsLocallyConstant (fun r : s => Related U z (fun x => F x p) (fun x => F x r)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun r => ?_
    obtain ⟨h1, h2⟩ := good r r.property
    filter_upwards [continuous_subtype_val.continuousAt.eventually (related_nhds hF h1 h2)]
      with r' e
    exact propext ⟨fun t => t.trans e.symm, fun t => t.trans e⟩
  exact (this.apply_eq_of_preconnectedSpace ⟨p, hp⟩ ⟨q, hq⟩).mp Related.refl

end Germ

open scoped SL2 in
public theorem isPreconnected_pos_det :
    IsPreconnected {L : ℂ →L[ℝ] ℂ | 0 < L.det} := by
  let M := (LinearMap.toContinuousLinearMap).symm.trans
    (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI)
  have det (L) : (M L).det = L.det := LinearMap.det_toMatrix _ _
  let φ (p : ℝ × SL2.G) := M.symm (p.1 • p.2.val)
  have h : Continuous φ :=
    M.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  have hpos : IsPreconnected (Ioi (0 : ℝ)) := isPreconnected_Ioi
  convert (hpos.prod isPreconnected_univ).image φ h.continuousOn using 1
  ext L
  rw [mem_ofPred, ← det]
  constructor
  · intro hl
    let r := Real.sqrt (M L).det
    have rp : 0 < r := Real.sqrt_pos.2 hl
    have d : (r⁻¹ • M L).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hl.le, inv_mul_cancel₀ hl.ne']
    refine ⟨(r, ⟨_, d⟩), ⟨rp, trivial⟩, ?_⟩
    change M.symm (r • r⁻¹ • M L) = L
    rw [smul_inv_smul₀ rp.ne', M.symm_apply_apply]
  · rintro ⟨⟨r, g⟩, ⟨rp : 0 < r, -⟩, rfl⟩
    change 0 < (M (M.symm (r • g.val))).det
    rw [M.apply_symm_apply, Matrix.det_smul, g.property, mul_one]
    exact pow_pos rp _

private abbrev Param := ℂ × (ℂ →L[ℝ] ℂ) × ℝ

variable {U : Set ℂ} {z : ℂ} {s : Set ℂ} {f : ℂ → ℂ}

/-- A positive smooth local diffeomorphism germ in a plane domain extends
to a global diffeomorphism fixing the complement of that domain. -/
public theorem extend_pos (op : IsOpen U) (conn : IsPreconnected U) (hz : z ∈ U)
    (hs : s ∈ 𝓝 z) (hf : ContDiffOn ℝ ∞ f s) (hz' : f z ∈ U)
    (hd : 0 < (fderiv ℝ f z).det) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      EqOn e id Uᶜ ∧ ⇑e =ᶠ[𝓝 z] f := by
  -- Remainder vanishing to second order
  let D := fderiv ℝ f z
  let R x := f x - f z - D (x - z)
  have rsm : ContDiffOn ℝ ∞ R s := by unfold R; fun_prop
  have rz : R z = 0 := by simp [R]
  have dlin (L : ℂ →L[ℝ] ℂ) : HasFDerivAt (fun x => L (x - z)) L z :=
    L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _)
  have dr : HasFDerivAt R (0 : ℂ →L[ℝ] ℂ) z := by
    rw [← sub_self D]
    exact (((hf.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt.sub_const _).sub (dlin D)
  -- Family: freely variable jet plus scaled remainder
  let F x : Param →L[ℝ] ℂ := {
    toFun := fun a => a.1 + a.2.1 (x - z) + a.2.2 • R x
    map_add' := by
      intros
      simp only [Prod.fst_add, Prod.snd_add, add_apply, add_smul]
      abel
    map_smul' := by intros; simp [smul_add, mul_smul]
    cont := by fun_prop }
  have sm : ContDiffOn ℝ ∞ F s := by
    refine contDiffOn_clm_apply.mpr fun a => ?_
    change ContDiffOn ℝ ∞ (fun x => a.1 + a.2.1 (x - z) + a.2.2 • R x) s
    fun_prop
  let p : Param := (z, ContinuousLinearMap.id ℝ ℂ, 0)
  let q : Param := (f z, D, 1)
  have hp : (fun x => F x p) = id := by funext x; simp [F, p]
  have hq : (fun x => F x q) = f := by funext x; simp [F, q, R]
  change Germ.Related U z id f
  rw [← hp, ← hq]
  have hc : IsPreconnected (U ×ˢ {L : ℂ →L[ℝ] ℂ | 0 < L.det} ×ˢ (univ : Set ℝ)) :=
    conn.prod (isPreconnected_pos_det.prod isPreconnected_univ)
  refine Germ.related_conn (p := p) (q := q) ?_ hc ?_
    ⟨hz, ?_, trivial⟩ ⟨hz', hd, trivial⟩
  · exact (eventually_eventually_nhds.mpr hs).mono (fun _ => sm.contDiffAt)
  · rintro a ⟨ha, hd', -⟩
    have h0 : F z a = a.1 := by simp [F, rz]
    have h1 : HasFDerivAt (fun x => F x a) a.2.1 z := by
      simpa only [smul_zero, add_zero] using!
        ((dlin a.2.1).const_add a.1).add (dr.const_smul a.2.2)
    rw [h0, h1.fderiv]
    exact ⟨op.mem_nhds ha, hd'⟩
  · simp [p, ContinuousLinearMap.det]

section
public theorem mirror_square (z : ℂ) :
    star (star z * Complex.I) * Complex.I = z := by
  simp [mul_assoc]

@[expose] public def mirror : ℂ ≃L[ℝ] ℂ where
  toFun z := star z * Complex.I
  map_add' := by simp [add_mul]
  map_smul' := by simp [mul_assoc]
  invFun z := star z * Complex.I
  left_inv := mirror_square
  right_inv := mirror_square
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

public lemma mirror_det : (mirror : ℂ →L[ℝ] ℂ).det = -1 := by
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mirror]

public lemma mirror_interior (hz : z ∈ interior patch) : mirror z ∈ interior patch := by
  rw [mem_interior_patch] at *
  simpa [mirror, add_comm] using And.intro hz.2.1 (And.intro hz.1 hz.2.2)

end

/-- Germ extension for either sign within the standard triangle. -/
public theorem extend_patch (hz : z ∈ interior patch)
    (hs : s ∈ 𝓝 z) (hf : ContDiffOn ℝ ∞ f s)
    (hz' : f z ∈ interior patch) (hd : (fderiv ℝ f z).det ≠ 0) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ⇑e =ᶠ[𝓝 z] f ∧
      (if 0 < (fderiv ℝ f z).det
       then EqOn e id (interior patch)ᶜ
       else EqOn e (fun w => star w * Complex.I) (interior patch)ᶜ) := by
  have c := convex_patch.interior.isPreconnected
  rcases hd.lt_or_gt with hn | hp
  · have hder := mirror.hasFDerivAt.comp z
      ((hf.contDiffAt hs).differentiableAt (by simp)).hasFDerivAt
    have hp : 0 < (fderiv ℝ (mirror ∘ f) z).det := by
      rw [hder.fderiv, show ∀ a b : ℂ →L[ℝ] ℂ, (a.comp b).det = a.det * b.det
        from fun a b => LinearMap.det_comp _ _, mirror_det]
      simpa
    obtain ⟨e, h1, h2, h3, h4⟩ := extend_pos isOpen_interior c hz hs
      (mirror.contDiff.comp_contDiffOn hf) (mirror_interior hz') hp
    simp only [ite_eq_right (not_lt.mpr hn.le)]
    refine ⟨e.trans mirror.symm.toHomeomorph, mirror.symm.contDiff.comp h1,
      h2.comp mirror.contDiff, ?_, fun _ hx => congrArg mirror.symm (h3 hx)⟩
    exact h4.mono fun x hx =>
      (congrArg mirror.symm hx).trans (mirror.symm_apply_apply (f x))
  · obtain ⟨e, h1, h2, h3, h4⟩ := extend_pos isOpen_interior c hz hs hf hz' hp
    simp only [ite_eq_left hp]
    exact ⟨e, h1, h2, h4, h3⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
