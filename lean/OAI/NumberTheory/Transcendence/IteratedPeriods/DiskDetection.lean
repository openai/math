module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk
public import Mathlib.RingTheory.Smooth.Basic
import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting Kähler differentials by analytic disks

At a complex point of a smooth affine algebra, every tangent vector is the
velocity of an analytic disk. Consequently, a Kähler differential vanishes
if it evaluates to zero on all such velocities.
-/

open Function Set Filter Topology MvPolynomial KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : Type*} [Field K] [Algebra K ℂ]
  {A : Type*} [CommRing A] [Algebra K A]

omit [Algebra K ℂ] in
private lemma exists_finite_generators [Algebra.FiniteType K A] :
    ∃ (n : ℕ) (a : Fin n → A), Surjective (aeval (R := K) a) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K A)
  refine ⟨n, f ∘ X, ?_⟩
  simpa [Function.comp_def, ← comp_aeval, aeval_X_left]

variable {ι : Type*} [Fintype ι]

private lemma analyticAt_aeval (p : MvPolynomial ι K) (x : ι → ℂ) :
    AnalyticAt ℂ (fun y => aeval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [aeval_C]; exact analyticAt_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ _ hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul ((ContinuousLinearMap.proj _ : (ι → ℂ) →L[ℂ] ℂ).analyticAt _)

private lemma fderiv_aeval_apply_tangent (p : MvPolynomial ι K) (a : ι → A) (x : AffineComplexPoint K A) (v : PointTangent x) :
    fderiv ℂ (fun y => aeval y p) (x ∘ a) (v ∘ a) = v (aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (analyticAt_aeval p _).differentiableAt (analyticAt_aeval q _).differentiableAt, add_apply, hp, hq]
  | mul_X p i hp =>
    let L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    simp only [map_mul, aeval_X]
    change fderiv ℂ ((fun y => aeval y p) * ⇑L) _ _ = _
    rw [fderiv_mul (analyticAt_aeval p _).differentiableAt L.differentiableAt, L.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hp, v.leibniz, show aeval (x ∘ a) p = x (aeval a p) from
      (AlgHom.congr_fun (comp_aeval a x) p).symm]
    rfl

/-- Every tangent vector of a smooth affine algebra is the velocity of an analytic disk. -/
public theorem exists_analyticDisk [Algebra.Smooth K A] (x : AffineComplexPoint K A) (v : PointTangent x) :
    ∃ γ : AnalyticDisk K A, γ.point 0 = x ∧ ∀ a, γ.velocity a = v a := by
  obtain ⟨n, a, surj⟩ := exists_finite_generators (K := K) (A := A)
  let y := x ∘ a
  obtain ⟨S, p, hp, hb, patch⟩ := exists_jacobian_patch surj (show y ∈ coordinatePoints K a from ⟨x, rfl⟩)
  let f (u : Fin n → ℂ) (i) := aeval u (p i)
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ f y)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hf : AnalyticAt ℂ f y := (contDiffAt_pi.mpr fun i => (analyticAt_aeval (p i) y).contDiffAt).analyticAt
  have hs : HasStrictFDerivAt f e.toContinuousLinearMap y := hf.hasStrictFDerivAt
  let g := hs.localInverse
  have hg : AnalyticAt ℂ g (f y) :=
    (hf.contDiffAt.to_localInverse hs.hasFDerivAt (by simp)).analyticAt
  let l (t : ℂ) := f y + t • e (v ∘ a)
  let u := g ∘ l
  have hl : AnalyticAt ℂ l 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have el : l 0 = f y := by simp [l]
  have dl : HasDerivAt l (e (v ∘ a)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const (e (v ∘ a))).const_add (f y)
  have hu : AnalyticAt ℂ u 0 := hg.comp_of_eq hl el
  have eu : u 0 = y := (congrArg g el).trans hs.localInverse_apply_image
  have du : HasDerivAt u (v ∘ a) 0 := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using hs.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl el.symm
  have lands : ∀ᶠ t in 𝓝 (0 : ℂ), u t ∈ coordinatePoints K a := by
    have tu := hu.continuousAt.tendsto
    have tl := hl.continuousAt.tendsto
    rw [eu] at tu
    rw [el] at tl
    filter_upwards [tu.eventually patch, tl.eventually hs.eventually_right_inverse] with t h ht
    apply h.mpr
    intro i hi
    change f (u t) = l t at ht
    change f (u t) i = _
    have ef : f y i = 0 := (mem_coordinatePoints_iff surj).mp ⟨x, rfl⟩ _ (hp i hi)
    have de := HasFDerivAt.unique hs.hasFDerivAt (hasFDerivAt_pi.mpr
      fun j => (analyticAt_aeval (p j) y).differentiableAt.hasFDerivAt)
    have ev : e (v ∘ a) i = 0 := by
      change e.toContinuousLinearMap (v ∘ a) i = 0
      rw [de]
      exact (fderiv_aeval_apply_tangent (p i) a x v).trans (by rw [hp i hi, map_zero])
    rw [ht]
    simp [l, ef, ev]
  have : Nonempty (AffineComplexPoint K A) := ⟨x⟩
  choose! point hpt using fun z : (Fin n → ℂ) => (show
    z ∈ coordinatePoints K a → ∃ t : AffineComplexPoint K A, t ∘ a = z from id)
  have eq (p : MvPolynomial (Fin n) K) :
      (fun t => point (u t) (aeval a p)) =ᶠ[𝓝 0] (fun t => aeval (u t) p) := by
    filter_upwards [lands] with t ht
    simpa only [AlgHom.comp_apply, ← Function.comp_def, hpt _ ht] using
      AlgHom.congr_fun (comp_aeval a (point (u t))) p
  let γ : AnalyticDisk K A := ⟨point ∘ u, fun b => by
    obtain ⟨p, rfl⟩ := surj b
    exact ((analyticAt_aeval _ _).comp hu).congr (eq p).symm⟩
  refine ⟨γ, ?_, fun b => ?_⟩
  · apply AlgHom.ext
    intro b
    obtain ⟨p, rfl⟩ := surj b
    exact (eq p).self_of_nhds.trans <|
      ((congrArg (fun y => aeval y p) eu).trans (AlgHom.congr_fun (comp_aeval a x) p).symm)
  · obtain ⟨p, rfl⟩ := surj b
    have dfu := (analyticAt_aeval p y).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 du eu.symm
    exact ((γ.hasDerivAt_velocity _).unique (dfu.congr_of_eventuallyEq (eq p))).trans (fderiv_aeval_apply_tangent p a x v)

/-- A function vanishing at every complex point of an affine algebra is nilpotent. -/
public theorem isNilpotent_of_forall_complexPoint_eq_zero [Algebra.FiniteType K A] {a : A}
    (h : ∀ x : AffineComplexPoint K A, x a = 0) : IsNilpotent a := by
  obtain ⟨n, b, surj⟩ := exists_finite_generators (K := K) (A := A)
  obtain ⟨p, rfl⟩ := surj a
  let I := RingHom.ker (aeval (R := K) b)
  have hp : p ∈ vanishingIdeal K (zeroLocus ℂ I) := by
    intro y hy
    obtain ⟨x, rfl⟩ := (mem_coordinatePoints_iff surj).mpr hy
    exact (AlgHom.congr_fun (comp_aeval b x) p).symm.trans (h x)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hp
  obtain ⟨k, hk⟩ := hp
  exact ⟨k, by rw [← map_pow]; exact hk⟩

/-- Algebraic 1-forms are detected by analytic disk velocities. -/
public theorem eq_zero_of_forall_contractDifferential_eq_zero [Algebra.Smooth K A] {ω : Ω[A⁄K]}
    (h : ∀ γ : AnalyticDisk K A, γ.contractDifferential ω = 0) : ω = 0 := by
  have red := OAI.NumberTheory.Transcendence.isReduced_of_smooth K A
  apply (Module.forall_dual_apply_eq_zero_iff A ω).mp
  intro l
  apply IsNilpotent.eq_zero
  apply isNilpotent_of_forall_complexPoint_eq_zero (K := K)
  intro x
  let v : PointTangent x :=
    .mk (fun a => x (l (D K A a))) (by simp) (by simp [Derivation.leibniz]) (by simp)
  obtain ⟨γ,x0,v0⟩ := exists_analyticDisk x v
  have eq (u) : γ.contractDifferential u = x (l u) := by
    have : u ∈ Submodule.span A (range (D K A)) :=
      by rw [span_range_derivation]; trivial
    induction this using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, rfl⟩ := hu
      rw [AnalyticDisk.contractDifferential_D, v0]
      rfl
    | zero =>
      exact (map_zero γ.contractDifferential).trans
        (((congrArg x (map_zero l)).trans (map_zero x)).symm)
    | add _ _ _ _ h h' => rw [map_add, map_add, map_add, h, h']
    | smul a t _ ih =>
      rw [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, smul_eq_mul, map_mul, ih]
      simp [x0]
  exact (eq ω).symm.trans (h γ)

end OAI.NumberTheory.Transcendence.IteratedPeriods
