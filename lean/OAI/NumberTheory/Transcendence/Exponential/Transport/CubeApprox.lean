module

import Mathlib.Analysis.Analytic.Polynomial

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Adapter
public import OAI.NumberTheory.Transcendence.Exponential.Transport.GridApprox
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp

/-!
# Approximation on the peak cube

The analytic cube comes with two coordinate systems: chart coordinates
(on the geometric fiber), and Fourier coordinates. Both are injective on
a full-measure subset and immersive; any nonempty chart pullback has full
measure, by testing holomorphic lines. The same full-measure condition
applies when staying away from fixed cut walls. Thus both directions
of polynomial approximation are available.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open AlgebraicGeometry Filter Matrix MeasureTheory Metric Set Topology
open Adapter Peak GridApprox

/-! ### Holomorphic lines -/

lemma line_open {X : Scheme} (x : ℂ → X.pt ℂ)
    (hc : Continuous (fun z => (x z).support))
    (ha : ∀ z, ∀ f, X.RegAt (x z).support f →
      AnalyticAt ℂ (fun w => (x w).eval f) z)
    (U : X.Opens) (z : ℂ) (h : ∃ᶠ w in 𝓝 z, (x w).support ∈ U) :
    ∀ᶠ w in 𝓝[≠] z, (x w).support ∈ U := by
  obtain ⟨V,haff,hz,-⟩ := exists_isAffineOpen_mem_and_subset
    (show (x z).support ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (V.isOpen.mem_nhds hz))
  have zb : z ∈ ball z r := mem_ball_self hr
  obtain ⟨w,hwu,hwb⟩ := (h.and_eventually (ball_mem_nhds z hr)).exists
  obtain ⟨s,leU,hs⟩ := haff.exists_basicOpen_le ⟨_,hwu⟩ (hball hwb)
  have eq (a) (ha : a ∈ ball z r) :
      (x a).support ∈ X.basicOpen s ↔ (x a).eval (X.rawOf V s) ≠ 0 := by
    rw [X.mem_basicOpen s _ (hball ha), Scheme.pt.eval_def, X.rawOf_apply s (hball ha),
      ← isUnit_iff_ne_zero, isUnit_map_iff (x a).evalOs]
    rfl
  have hf : AnalyticOnNhd ℂ (fun a => (x a).eval (X.rawOf V s)) (ball z r) :=
    fun a hb => ha _ _ (X.regOn_rawOf V s _ (hball hb))
  rcases (hf z zb).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact ((eq w hwb).mp hs (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z r).isPreconnected zb h hwb)).elim
  · filter_upwards [h, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with a ha hb
    exact leU ((eq a hb).mpr ha)

/-! ### Geometry on the cube -/

private lemma unique_in_interval {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (m : ℤ) (h : (x : ℂ) - y = m) : (x : ℂ) = y := by
  have h' : x - y = m := by exact_mod_cast h
  have hm : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  norm_cast at hm
  rw [show m = 0 by omega, Int.cast_zero, sub_eq_zero] at h
  exact h

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {ι : Type} [DecidableEq ι] [Fintype ι] {n : ℕ}
  (P Q : Peak K ι) (U : Chart P) (V : Chart Q)

def cubeBasis : (ι → ℂ) ≃L[ℂ] P.geom.Lie (fiber qbar) :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv _ _
      (GeneralLinearGroup.toLin P.Ω)).trans
    (AGp.extendBasis _ P.dGeom).equivFun.symm).toContinuousLinearEquiv

lemma cubeBasis_apply (x) :
    cubeBasis P x = (AGp.extendBasis _ P.dGeom).equivFun.symm (P.Ω.val *ᵥ x) := rfl

lemma cube_eq (x) : P.cube x = P.geom.exp _ (cubeBasis P x) := rfl

/-- Pullback of chart along cube. -/
def domain : Set (ι → ℂ) := {x | (P.cube x).val.support ∈ U.U}

/-- Coordinates on cube. -/
def coord (x : ι → ℂ) : U.I → ℂ := U.ev (P.cube x).val

section
variable [PeakGeometry]

lemma coord_inj {x y : ι → ℝ} (hx : x ∈ GridApprox.cube ι) (hy : y ∈ GridApprox.cube ι)
    (hxu : incl x ∈ domain P U) (hyu : incl y ∈ domain P U)
    (he : coord P U (incl x) = coord P U (incl y)) : incl x = incl y := by
  have h : P.cube (incl x - incl y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact AGp.pt.ext (U.pt_ext hxu hyu (by simp [AGp.pt.property]) he)
  obtain ⟨m,hm⟩ := P.int_of_cube_eq_zero h
  funext i
  exact unique_in_interval (hx i trivial) (hy i trivial) (m i) (congrFun hm i)

variable [NeZero n] (h : P.Adapted) (y : ι → ZMod n)
include h

lemma cube_point :
    P.cube (point y) = P.geom.ratMap _ (P.gridGeom y) := by
  rw [funext (point_apply y)]
  exact P.cube_grid h y

lemma point_mem : point y ∈ domain P U ↔ Here P U y := by
  change (P.cube _).val.support ∈ U.U ↔ _
  rw [cube_point P h, AGp.val_ratMap, Scheme.pt.support_map]
  rfl

lemma coord_point :
    coord P U (point y) = algebraMap qbar ℂ ∘ coords P U y := by
  rw [coord, cube_point P h, AGp.val_ratMap, fiber, Sp.toRingHom_pt]
  exact funext fun i => U.ev_map _ _ i

end

section
variable [AGp.ExpTheory]

lemma continuous_support :
    Continuous (fun x => (P.cube x).val.support) :=
  Scheme.pt.continuous_support.comp (AGp.continuous_val.comp
    ((AGp.continuous_exp ..).comp (cubeBasis P).continuous))

lemma isOpen_domain : IsOpen (domain P U) :=
  U.U.isOpen.preimage (continuous_support P)

variable {x : ι → ℂ}

lemma analyticAt_eval (f : P.geom.alg.X.Raw)
    (hf : P.geom.alg.X.RegAt (P.cube x).val.support f) :
    AnalyticAt ℂ (fun z => (P.cube z).val.eval f) x :=
  (AGp.analyticAt_exp (cubeBasis P x) f hf).comp ((cubeBasis P).analyticAt _)

lemma ae_domain (hne : (domain P U).Nonempty) :
    ∀ᵐ x ∂vol ι, incl x ∈ domain P U := by
  refine ae_restrict_of_ae (ae_of_lines _ (isOpen_domain P U) hne (fun a b z => ?_))
  exact line_open (fun w => (P.cube (a + w • b)).val)
    ((continuous_support P).comp (by fun_prop))
    (fun w f hf => (analyticAt_eval P f hf).comp (f := fun w => a + w • b) (by fun_prop)) U.U z

lemma analyticAt_coord (hx : x ∈ domain P U) : AnalyticAt ℂ (coord P U) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_eval P _ (U.reg i _ hx)

lemma fderiv_coord (hx : x ∈ domain P U) (v i) :
    fderiv ℂ (coord P U) x v i =
      (AGp.translate (P.cube x) (cubeBasis P v)).raw (U.z i) := by
  have e := (fderiv_apply (analyticAt_coord P U hx).differentiableAt i).symm.trans
    (((AGp.hasFDerivAt_exp (cubeBasis P x) _ (U.reg i _ hx)).comp x
      (cubeBasis P).hasFDerivAt).fderiv)
  exact congrArg (fun f => f v) e

lemma fderiv_coord_injective (hx : x ∈ domain P U) :
    Function.Injective (fderiv ℂ (coord P U) x) := by
  intro a b h
  apply (cubeBasis P).injective
  apply (AGp.translate (P.cube x)).injective
  apply Scheme.Hom.Tangent.dualPt_injective
  apply U.pt_ext
  · rwa [Scheme.Hom.Tangent.support_dualPt]
  · rwa [Scheme.Hom.Tangent.support_dualPt]
  · simp only [Scheme.Hom.Tangent.pt_dualPt]
  · funext i
    rw [AChart.ev, AChart.ev, Scheme.Hom.Tangent.eval_dualPt,
      Scheme.Hom.Tangent.eval_dualPt, ← fderiv_coord P U hx,
      ← fderiv_coord P U hx, h]

end

/-! ### Cut walls -/

omit [DecidableEq ι] in
private lemma ae_floor (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᵐ x ∂volume, ContinuousAt (fun y => ⌊f y⌋) x := by
  by_cases hf : f = 0
  · subst f
    exact Eventually.of_forall fun _ => continuousAt_const
  have hn (n : ℤ) : ∀ᵐ x ∂volume, f x ≠ n := by
    let s : AffineSubspace ℝ (ι → ℝ) :=
      { carrier := {x | f x = n}
        smul_vsub_vadd_mem' := by
          simp only [mem_ofPred, vadd_eq_add, vsub_eq_sub]
          intro c a b t ha hb ht
          simp [ha,hb,ht] }
    have hne : s ≠ ⊤ := by
      intro h
      have h' (x) : f x = n := show x ∈ s from h.symm ▸ AffineSubspace.mem_top ..
      exact hf (LinearMap.ext fun x => (h' x).trans (by rw [← h' 0, map_zero]; rfl))
    simp only [ae_iff, not_ne_iff]
    exact Measure.addHaar_affineSubspace volume s hne
  filter_upwards [ae_all_iff.mpr hn] with x hx
  rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure]
  simp only [Int.floor_eq_iff]
  exact f.continuous_of_finiteDimensional.continuousAt
    (Ico_mem_nhds ((Int.floor_le _).lt_of_ne (hx _).symm) (Int.lt_floor_add_one _))

variable (u : Q.L →+ P.L)

private def floorArg (i : Fin P.r) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, (u (Q.b j).u i : ℝ) • LinearMap.proj j

private def cuts (x : ι → ℂ) : P.L :=
  fun i => ⌊floorArg P Q u i (fun j => (x j).re)⌋

omit [NumberField K] [DecidableEq ι] in
private lemma ae_cuts : ∀ᵐ x ∂vol ι, ContinuousAt (cuts P Q u) (incl x) := by
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_all_iff.mpr (fun i => ae_floor (floorArg P Q u i))] with x hx
  refine continuousAt_pi.mpr fun i => ContinuousAt.comp (x := incl x)
    (g := fun y => ⌊floorArg P Q u i y⌋) (f := fun (w : ι → ℂ) j => (w j).re) ?_
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)).continuousAt
  simpa using hx i

omit [DecidableEq ι] in
private lemma cuts_point [PeakGeometry] [NeZero n] (h : Q.Adapted) (y : ι → ZMod n) :
    cuts P Q u (point y) = cut P Q u y := by
  funext i
  have e : floorArg P Q u i (fun j => (point y j).re) = u (Q.tag y) i / (n : ℝ) := by
    rw [← h.box_tag, box, Module.Basis.equivFun_symm_apply]
    simp only [AGp.Lambda.u_sum, AGp.Lambda.u_zsmul, map_sum, map_zsmul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.sum_div, floorArg, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, point, incl_apply, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [cuts, e, Int.floor_div_natCast, Int.floor_intCast, cut]

/-! ### Fourier coordinates -/

section
omit [DecidableEq ι]

def phases (x : ι → ℂ) : ι → ℂ :=
  fun i => Complex.exp (tatePeriod * x i)

omit [Fintype ι] in
lemma phases_inj {x y : ι → ℝ} (hx : x ∈ GridApprox.cube ι) (hy : y ∈ GridApprox.cube ι)
    (he : phases (incl x) = phases (incl y)) : incl x = incl y := by
  funext i
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun he i)
  refine unique_in_interval (hx i trivial) (hy i trivial) m
    (mul_left_cancel₀ tatePeriod_ne_zero ?_)
  dsimp only [incl, tatePeriod] at hm ⊢
  linear_combination hm

lemma analyticAt_phases (x : ι → ℂ) : AnalyticAt ℂ phases x := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (analyticAt_const.mul ((ContinuousLinearMap.proj i).analyticAt x)).cexp

lemma fderiv_phases (x v : ι → ℂ) (i) :
    fderiv ℂ phases x v i = phases x i * (tatePeriod * v i) := by
  have e := (fderiv_apply (analyticAt_phases x).differentiableAt i).symm.trans
    ((((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := x)).const_mul tatePeriod).cexp.fderiv)
  exact congrArg (fun f => f v) e

lemma fderiv_phases_injective (x : ι → ℂ) : Function.Injective (fderiv ℂ phases x) := by
  intro a b h
  funext i
  simpa [fderiv_phases, phases, Complex.exp_ne_zero] using congrFun h i

def wave (q x : ι → ℂ) : ℂ :=
  Complex.exp (tatePeriod * dotProduct q x)

private def pairing : (ι → ℂ) →L[ℂ] (ι → ℂ) →L[ℂ] ℂ :=
  tatePeriod • LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℂ ℂ))

lemma analyticAt_wave (q x : ι → ℂ) : AnalyticAt ℂ (wave q) x :=
  ((pairing q).analyticAt x).cexp

lemma fderiv_wave (q x v : ι → ℂ) :
    fderiv ℂ (wave q) x v = wave q x * (tatePeriod * dotProduct q v) :=
  congrArg (fun f => f v) ((pairing q).hasFDerivAt (x := x)).cexp.fderiv

private lemma bounded_waves (x : ι → ℂ) :
    AnalyticBoundedAt (fun r => wave '' {q | ‖q‖ ≤ r}) x := by
  refine ⟨‖pairing (ι := ι)‖ * (‖x‖ + 1), by positivity, ?_⟩
  filter_upwards [continuous_norm.continuousAt (gt_mem_nhds (lt_add_one ‖x‖))] with y hy
  rintro r hr _ ⟨q,hq,rfl⟩
  refine ⟨analyticAt_wave _ _, ?_⟩
  change ‖q‖ ≤ r at hq
  rw [wave,Complex.norm_exp,Real.exp_le_exp,mul_right_comm]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (pairing.le_opNorm₂ q y)
  gcongr
  exact hy.le

end


/-! ### Transfer to chart coordinates -/

open MvPolynomial

variable [AGp.ExpTheory] {η : ℝ}

lemma analyticAt_eval_coord (f : MvPolynomial U.I ℂ) {x} (hx : x ∈ domain P U) :
    AnalyticAt ℂ (fun z => eval (coord P U z) f) x :=
  AnalyticAt.aeval_mvPolynomial
    (analyticAt_pi_iff.mp (analyticAt_coord P U hx)) f

/-- High coverage of one level. -/
def Most (η : ℝ) (R : (ι → ZMod n) → Prop) : Prop :=
  ∃ s : Set (ι → ZMod n), (sᶜ.ncard : ℝ) ≤ η * Nat.card (ι → ZMod n) ∧ ∀ y ∈ s, R y

/-- Left transfer: one wave by a low-height polynomial in chart coordinates,
on fixed-radius balls. -/
lemma left_approx [PeakGeometry] (hne : (domain P U).Nonempty) (hη : 0 < η) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧
      ∀ᶠ n in atTop, ∀ r : ℝ, 1 ≤ r → ∀ q : ι → ℂ, ‖q‖ ≤ r →
        ∃ f : MvPolynomial U.I qbar, SmallPoly (B*r) f ∧
          Most η (fun y : ι → ZMod n => ∀ z ∈ ball (point y) δ, z ∈ domain P U ∧
            ‖eval (coord P U z) (f.map (algebraMap qbar ℂ)) - wave q z‖ ≤ Real.exp (-r)) := by
  let S := GridApprox.cube ι ∩ incl ⁻¹' domain P U
  have inj : InjOn (coord P U) (incl '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact coord_inj P U hx.1 hy.1 hx.2 hy.2
  obtain ⟨t,C,δ,⟨B,hB,approx⟩,hC,bnd,hδ,grids⟩ := fast S
    (ae_cube.and (ae_domain P U hne)) _ inj (fun r => wave '' {q | ‖q‖ ≤ r})
    (fun _ z => z ∈ domain P U) (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨analyticAt_coord P U hx.2, fderiv_coord_injective P U hx.2, bounded_waves _,
        continuous_snd.continuousAt ((isOpen_domain P U).mem_nhds hx.2)⟩) hη
  refine ⟨2*B+7,δ,by linarith,hδ, ?_⟩
  filter_upwards [grids] with n hn
  obtain ⟨s,hs,good⟩ := hn
  intro r hr q hq
  obtain ⟨g,hg,he⟩ := approx r hr _ ⟨q,hq,rfl⟩ (2*r) (by linarith)
  obtain ⟨f,hf,hfe⟩ := SmallPoly.round_eval _ hg.nonneg g hg.degree hg.norm_le hC
    (Real.exp_pos (-(2*r)))
  refine ⟨f,hf.mono (by linarith), s,hs,fun y hy z hz => ?_⟩
  obtain ⟨ht,hzu⟩ := good y hy z hz
  constructor
  · exact hzu
  · refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hfe _ fun i => (norm_le_pi_norm _ i).trans (bnd z ht)) (he z ht)).trans ?_)
    rw [← mul_two, show -r = -(2*r) + r by ring, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp r]

/-! ### Right transfer, with cuts -/

private def diced (f : P.L → MvPolynomial V.I ℂ) (x : ι → ℂ) : ℂ :=
  eval (coord Q V x) (f (cuts P Q u x))

private lemma bounded_diced {x} (hx : x ∈ domain Q V)
    (hc : ContinuousAt (cuts P Q u) x) :
    AnalyticBoundedAt (fun r => diced P Q V u '' {f | ∀ i, PolyCost r (f i)}) x := by
  rw [ContinuousAt, nhds_discrete P.L, tendsto_pure] at hc
  refine ⟨1+‖coord Q V x‖, by positivity, ?_⟩
  filter_upwards [(isOpen_domain Q V).mem_nhds hx, eventually_eventually_nhds.mpr hc,
    (analyticAt_coord Q V hx).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))] with y hy hcuts hnorm
  rintro r hr _ ⟨f,hf,rfl⟩
  change ∀ i, PolyCost r (f i) at hf
  constructor
  · apply (analyticAt_eval_coord Q V (f (cuts P Q u x)) hy).congr
    filter_upwards [hcuts] with w hw
    rw [diced, hw]
  · exact (hf _).eval_le (norm_nonneg _) fun i =>
      (norm_le_pi_norm _ i).trans (hnorm.le.trans (Real.add_one_le_exp _))

lemma right_approx [PeakGeometry] (h : Q.Adapted) (hne : (domain Q V).Nonempty)
    (hη : 0 < η) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧
      ∀ᶠ n in atTop, ∀ r : ℝ, 1 ≤ r → ∀ f : P.L → MvPolynomial V.I ℂ,
        (∀ i, PolyCost r (f i)) → ∃ g : MvPolynomial ι ℂ, PolyCost (B*r) g ∧
          Most η (fun y : ι → ZMod n => ∀ z ∈ ball (point y) δ, z ∈ domain Q V ∧
            ‖eval (coord Q V z) (f (cut P Q u y)) - eval (phases z) g‖ ≤ Real.exp (-r)) := by
  let S := (GridApprox.cube ι ∩ incl ⁻¹' domain Q V) ∩
    {x | ContinuousAt (cuts P Q u) (incl x)}
  have inj : InjOn phases (incl '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact phases_inj hx.1.1 hy.1.1
  obtain ⟨t,C,δ,⟨B,hB,approx⟩,-,-,hδ,grids⟩ := fast S
    ((ae_cube.and (ae_domain Q V hne)).and (ae_cuts P Q u)) _ inj
    (fun r => diced P Q V u '' {f | ∀ i, PolyCost r (f i)})
    (fun w z => z ∈ domain Q V ∧ cuts P Q u w = cuts P Q u z) (by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨analyticAt_phases _, fderiv_phases_injective _,
        bounded_diced P Q V u hx.1.2 hx.2, ?_⟩
      have hc : ContinuousAt (cuts P Q u) (incl x) := hx.2
      rw [ContinuousAt, nhds_discrete P.L, tendsto_pure] at hc
      filter_upwards [continuous_fst.continuousAt.eventually hc,
        continuous_snd.continuousAt.eventually hc,
        continuous_snd.continuousAt.eventually ((isOpen_domain Q V).eventually_mem hx.1.2)]
        with v h₁ h₂ h₃
      exact ⟨h₃,h₁.trans h₂.symm⟩) hη
  refine ⟨B,δ,hB,hδ, ?_⟩
  filter_upwards [grids, eventually_gt_atTop 0] with n hn hn0
  have : NeZero n := ⟨hn0.ne'⟩
  obtain ⟨s,hs,good⟩ := hn
  intro r hr f hf
  obtain ⟨g,hg,he⟩ := approx r hr _ ⟨f,hf,rfl⟩ r le_rfl
  refine ⟨g,hg,s,hs,fun y hy z hz => ?_⟩
  obtain ⟨ht,hzu,hc⟩ := good y hy z hz
  rw [← cuts_point P Q u h y, hc, norm_sub_rev]
  exact ⟨hzu,he z ht⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
