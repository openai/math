module

public import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Eichler primitives

Analytic input to P1 cor:C-forms. For weight `n+2` cusp forms we take the
tensor-valued Eichler integral with basepoint at infinity. We specify
the rationality property `Transport` of its discrepancy cocycle needed
to identify the modular planes in Kuga–Sato. We prove the derivative
and transformation laws.

## Plan for proving transport (positive n)

We give a shortcut via boundary values. The scalar Eichler integral
(vertical integral of `f(t)(t-z)^n`) is continuous on the closed
upper half-plane, as `n>0`. Write E for its restriction to the real line.
For a newform we want to apply a discontinuous field automorphism σ to
the Eichler cocycle. We do this via σE on the rationals.

First, σE on the rationals is still uniformly continuous. Indeed we have a
finite family of such functions (from the SL₂(ℤ) slashes). Each F transforms
into another F' upon integral translation; also `F(x) = P(x) ± x^n F'(-1/x)`
for some polynomial P. On `|x| < 3/4` this recurrence contracts; also
steps decrease denominators. Thus bounded, then continuous by the same
contraction.

So we get a continuous periodic function. Hecke recurrences for E (from
its explicit Fourier coefficients) involve translations and scalings of
the rational argument; they persist. Continuous solutions to the Hecke
recurrences are determined by Fourier coefficients at ±1 (constant forced
zero using Hecke bound). Thus this new function is a combination of
the boundary function for the newform transformed by σ and the complex
conjugate boundary function for its coefficient conjugate (as needed for the
anti-holomorphic part). This gives Eichler rationality as needed via
`transport_of_edge`.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane hiding I
open Complex Filter MeasureTheory
open scoped Topology MatrixGroups ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler

variable {n : ℕ}

/-- Tensor index. -/
abbrev Index (n : ℕ) := Fin n → Fin 2

/-- Components of the tensor power of the vector `(z, 1)`. -/
def weight (b : Index n) (z : ℂ) := ∏ i, ![z, 1] (b i)

/-- Eichler primitive. -/
def prim (f : ℍ → ℂ) (b : Index n) (z : ℂ) :=
  -I * ∫ t : ℝ in Set.Ioi 0, f (ofComplex (z + t * I)) * weight b (z + t * I)

/-- Discrepancy cocycle (value at basepoint i). -/
def coc (f : ℍ → ℂ) (γ : SL(2, ℤ)) (b : Index n) : ℂ :=
  prim f b (γ • UpperHalfPlane.I : ℍ) -
  ∑ b' : Index n, (∏ i, (γ (b i) (b' i) : ℂ)) * prim f b' I

/-- Rationality property: `σ` transports the cocycle of `f` into the span
of that of `g` and the conjugate of that of `h` (to be instantiated at a
normalized newform, its `σ`-transform and that form's coefficient conjugate). -/
def Transport (σ : Gal(ℂ/ℚ)) (n : ℕ) (Γ : Subgroup SL(2, ℤ)) (f g h : ℍ → ℂ) : Prop :=
  ∃ x y : ℂ, ∀ γ ∈ Γ, ∀ b : Index n,
    σ (coc f γ b) = x * coc g γ b + y * conj (coc h γ b)

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

section Bounds

open Asymptotics

theorem cusp_bound (f : CuspForm Γ ((n : ℤ) + 2)) (a : ℝ) (ha : (n+2 : ℝ) / 2 ≤ a) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.im → ‖f (ofComplex z)‖ ≤ C / z.im ^ a := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  push_cast at hC
  obtain ⟨c, hc, h⟩ := CuspFormClass.exp_decay_atImInfty' f
  obtain ⟨D, hD, hd⟩ := h.exists_pos
  have he : ∀ᶠ τ in atImInfty, ‖f τ‖ * τ.im ^ a ≤ D := by
    filter_upwards [hd.bound, tendsto_comap.eventually ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      a c hc).eventually_le_const zero_lt_one)] with τ hτ he
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hτ
    grw [hτ, mul_assoc, mul_comm (Real.exp _) _, he, mul_one]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_comap.mp he)
  let b := ((n:ℝ)+2)/2
  refine ⟨max D (|C| * M ^ (a-b)), hD.trans_le (le_max_left ..), fun z hz => ?_⟩
  rw [ofComplex_apply_of_im_pos hz, le_div_iff₀ (by positivity)]
  rcases le_total M z.im with hm | hm
  · exact le_max_of_le_left (hM _ hm _ rfl)
  · apply le_max_of_le_right
    nth_rw 1 [show a = b + (a-b) by ring]
    rw [Real.rpow_add hz]
    rw [← mul_assoc]
    gcongr
    exact ((le_div_iff₀ (by positivity)).mp (hC _)).trans (le_abs_self C)

end Bounds

open Metric Set

private theorem hol_ray_integral {F : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im)
    (hol : DifferentiableOn ℂ F {w | 0 < w.im})
    (B : ℝ → ℝ) (hB : IntegrableOn B (Ioi 0)) (hB' : Tendsto B atTop (𝓝 0))
    (bound : ∀ᶠ w in 𝓝 z, ∀ t : ℝ, 0 < t → ‖F (w + t * I)‖ ≤ B t) :
    IntegrableOn (fun t : ℝ => F (z + t * I)) (Ioi 0) ∧
    HasDerivAt (fun w => -I * ∫ t : ℝ in Ioi 0, F (w + t * I)) (F z) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let H := {w : ℂ | 0 < w.im}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨r, hr, rb⟩ := Metric.mem_nhds_iff.mp ((eventually_mem_set.mpr (hH.mem_nhds hz)).and bound)
  let s := ball z (r/2)
  have hs : s ∈ 𝓝 z := ball_mem_nhds _ (half_pos hr)
  have mem (w) (hw : w ∈ ball z r) (t : ℝ) (ht : 0 ≤ t) : w + t * I ∈ H := by
    simpa [H] using add_pos_of_pos_of_nonneg (show 0 < w.im from (rb hw).1) ht
  have ae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have sz : s ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  have meas {G : ℂ → ℂ} (h : DifferentiableOn ℂ G H) {w} (hw : w ∈ s) :
      AEStronglyMeasurable (fun t : ℝ => G (w + t * I)) μ :=
    (h.continuousOn.comp (by fun_prop) (fun t ht => mem w (sz hw) t (mem_Ioi.mp ht).le)).aestronglyMeasurable
      measurableSet_Ioi
  have integ : Integrable (fun t : ℝ => F (z + t * I)) μ :=
    hB.mono' (meas hol (mem_of_mem_nhds hs)) (ae.mono bound.self_of_nhds)
  refine ⟨integ, ?_⟩
  have der (w : ℂ) (hw : w ∈ ball z r) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F (deriv F (w+t*I)) (w+t*I) :=
    (hol.differentiableAt (hH.mem_nhds (mem w hw t ht))).hasDerivAt
  have hd (t : ℝ) (ht : 0 < t) (w) (hw : w ∈ ball z r) :
      HasDerivAt (fun v => F (v+t*I)) (deriv F (w+t*I)) w :=
    (der w hw t ht.le).comp_add_const
  have bd (t : ℝ) (ht : 0 < t) (w) (hw : w ∈ s) :
      ‖deriv F (w+t*I)‖ ≤ B t / (r/2) := by
    rw [← (hd t ht _ (sz hw)).deriv]
    have hdc : DifferentiableOn ℂ (fun v => F (v+t*I)) (ball z r) :=
      fun v hv => (hd t ht _ hv).differentiableAt.differentiableWithinAt
    have sub : closedBall w (r/2) ⊆ ball z r := fun v hv => mem_ball.mpr (by
      linarith [dist_triangle v w z, mem_ball.mp hw, mem_closedBall.mp hv])
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hdc.diffContOnCl_ball sub)
      (fun v hv => (rb (sub (sphere_subset_closedBall hv))).2 t ht)
  obtain ⟨integ', deriv'⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => F (w+(t:ℝ)*I)) (F' := fun w t => deriv F (w+t*I))
    hs (eventually_mem_set.mpr hs |>.mono fun _ => meas hol)
    integ (meas (hol.deriv hH) (mem_of_mem_nhds hs)) (ae.mono bd) (hB.div_const _)
    (ae.mono fun t ht _ hw => hd t ht _ (sz hw))
  have tend : Tendsto (fun t : ℝ => F (z+t*I)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono bound.self_of_nhds) hB'
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (fun v : ℝ => F (z+v*I)) (I * deriv F (z+t*I)) t := by
    simpa [Function.comp_def] using (der z (mem_ball_self hr) t ht).scomp t
      (((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add z)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' d (integ'.const_mul I) tend
  rw [integral_const_mul] at e
  convert! deriv'.const_mul (-I) using 1
  dsimp only [μ]
  rw [neg_mul, e]
  simp

variable (f : CuspForm Γ ((n : ℤ) + 2))

theorem norm_weight_le (b : Index n) (z : ℂ) : ‖weight b z‖ ≤ (‖z‖+1)^n := by
  rw [weight, norm_prod]
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  generalize b i = j
  fin_cases j <;> simp

private theorem prim_aux (b : Index n) (z : ℍ) :
    IntegrableOn (fun t : ℝ => f (ofComplex (z + t * I)) * weight b (z + t * I)) (Ioi 0) ∧
    HasDerivAt (prim f b) (f z * weight b z) z := by
  obtain ⟨C, hc, hC⟩ := cusp_bound f (n+2) (by linarith)
  let a := z.im/2
  have ha : 0 < a := half_pos z.im_pos
  let M := 1 + (‖(z:ℂ)‖+2)/a
  have hM : 1 ≤ M := by exact le_add_of_nonneg_right (by positivity)
  let B (t : ℝ) := (C * M^n) * (a + t)^(-2:ℝ)
  let F (w : ℂ) := f (ofComplex w) * weight b w
  rw [show f z * weight b z = F z by simp [F]]
  apply hol_ray_integral z.im_pos (F := F) _ B
  · apply Integrable.const_mul
    have := ((measurePreserving_add_left volume a).integrableOn_comp_preimage
      (Homeomorph.addLeft a).measurableEmbedding).mpr
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha)
    simpa [IntegrableOn, Function.comp_def] using this
  · have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp
      (tendsto_atTop_add_const_left atTop a tendsto_id)
    simpa [B] using this.const_mul (C * M^n)
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖(z:ℂ)‖),
      Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (half_lt_self z.im_pos))]
      with w hw hw'
    intro t ht
    have ub : ‖w + t * I‖ + 1 ≤ M * (a+t) := by
      grw [norm_add_le, hw.le]
      rw [norm_mul, norm_I, norm_real, Real.norm_of_nonneg ht.le]
      rw [mul_add]
      have : M * a = a + (‖(z:ℂ)‖+2) := by dsimp [M]; field_simp
      nlinarith
    have lb : a+t ≤ (w+t*I).im := by simpa using add_le_add_left hw'.le t
    simp only [F, norm_mul]
    grw [norm_weight_le, ub, hC _ ((by positivity : 0<a+t).trans_le lb), ← lb]
    apply le_of_eq
    unfold B
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_neg (by positivity)]
    field_simp
    rw [mul_pow]
  · unfold F
    refine (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).mul ?_
    apply Differentiable.differentiableOn
    unfold weight
    apply Differentiable.fun_finsetProd
    intro i _
    generalize b i = j
    fin_cases j
    · exact differentiable_id
    · exact differentiable_const _

theorem prim_integrable (b : Index n) (z : ℍ) :
    IntegrableOn (fun t : ℝ => f (ofComplex (z + t * I)) * weight b (z + t * I)) (Ioi 0) :=
  (prim_aux f b z).1

theorem prim_deriv (b : Index n) (z : ℍ) :
    HasDerivAt (prim f b) (f z * weight b z) z :=
  (prim_aux f b z).2

open ModularForm Finset

variable {Δ : Subgroup (GL (Fin 2) ℝ)} [Δ.IsArithmetic]

def rep (γ : SL(2, ℤ)) (b b' : Index n) : ℂ := ∏ i, (γ (b i) (b' i) : ℂ)

/-- Generalized discrepancy; intended for `g = f|γ`. -/
def cross (f g : ℍ → ℂ) (γ : SL(2, ℤ)) (b : Index n) : ℂ :=
  prim f b (γ • UpperHalfPlane.I : ℍ) -
  ∑ b' : Index n, rep γ b b' * prim g b' I

theorem upper_const (F : ℂ → ℂ) (h : ∀ z : ℍ, HasDerivAt F 0 z)
    (z w : ℍ) : F z = F w :=
  (isOpen_lt continuous_const Complex.continuous_im).is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun x hx => (h ⟨x, hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (h ⟨x, hx⟩).deriv)
    z.im_pos w.im_pos

theorem weight_transform (γ : SL(2, ℤ)) (b : Index n) (z : ℍ) :
    ∑ b' : Index n, rep γ b b' * weight b' z =
      denom γ z ^ n * weight b (γ • z : ℍ) := by
  have one (j : Fin 2) :
      ∑ h : Fin 2, (γ j h : ℂ) * ![(z:ℂ), 1] h =
        denom γ z * ![((γ • z : ℍ):ℂ), 1] j := by
    fin_cases j
    · have e : ((γ • z : ℍ):ℂ) = num γ z / denom γ z :=
        coe_smul_of_det_pos (by simp) _
      rw [e]
      simp [Fin.sum_univ_two, num, mul_div_cancel₀ _ (denom_ne_zero _ _)]
    · simp [Fin.sum_univ_two, denom]
  have h := Fintype.prod_sum (fun i j => (γ (b i) j : ℂ) * ![(z:ℂ), 1] j)
  simpa [one, weight, rep, prod_mul_distrib] using h.symm

theorem prim_transform (g : CuspForm Δ ((n : ℤ) + 2))
    (γ : SL(2, ℤ)) (hg : (f : ℍ → ℂ) ∣[(n : ℤ)+2] γ = ⇑g) (b : Index n) (z : ℍ) :
    prim f b (γ • z : ℍ) - ∑ b' : Index n, rep γ b b' * prim g b' z =
      cross f g γ b := by
  let gz (w : ℂ) : ℂ := ((γ • ofComplex w : ℍ):ℂ)
  have eg (w : ℍ) : gz w = ((γ • w : ℍ):ℂ) := by simp only [gz, ofComplex_apply]
  let F (w : ℂ) := prim f b (gz w) - ∑ b' : Index n, rep γ b b' * prim g b' w
  rw [cross, ← eg, ← eg]
  apply upper_const F _ z UpperHalfPlane.I
  intro w
  have d : HasDerivAt gz (1 / denom γ w ^ 2) w := by
    have h : Matrix.det ((γ : GL (Fin 2) ℝ).val) = 1 :=
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ).det_coe
    simpa only [h, ofReal_one] using!
      (hasStrictDerivAt_smul (g := γ) (h.symm ▸ zero_lt_one) w).hasDerivAt
  have h₁ := prim_deriv f b (γ • w)
  rw [← eg] at h₁
  convert! (h₁.comp (w:ℂ) d).sub (HasDerivAt.fun_sum
    (fun b' (_ : b' ∈ Finset.univ) => (prim_deriv g b' w).const_mul (rep γ b b'))) using 1
  simp_rw [eg, mul_left_comm (rep _ _ _) (g w), ← mul_sum, weight_transform]
  rw [← hg, SL_slash_apply, zpow_neg, zpow_add₀ (denom_ne_zero _ _), zpow_natCast, zpow_ofNat]
  field_simp [denom_ne_zero]
  simp

theorem prim_sub (γ : SL(2, ℤ)) (hγ : (γ : GL (Fin 2) ℝ) ∈ Γ) (b : Index n) (z : ℍ) :
    prim f b (γ • z : ℍ) -
      ∑ b' : Index n, (∏ i, (γ (b i) (b' i) : ℂ)) * prim f b' z = coc f γ b :=
  prim_transform f f γ (SlashInvariantFormClass.slash_action_eq f _ hγ) b z

/-! ## Boundary function

Positive `n` now. Contracting the Eichler integral against the row
`(1,-z)` gives a scalar function extending continuously to the boundary.
We can write its transformation law homogeneously and thereby recover
the discrepancy from **boundary values on rational rays**.
-/

def kernel (n : ℕ) (f : ℍ → ℂ) (z : ℂ) (t : ℝ) :=
  f (ofComplex (z + t * I)) * (t * I) ^ n

def edge (n : ℕ) (f : ℍ → ℂ) (z : ℂ) :=
  -I * ∫ t : ℝ in Set.Ioi 0, kernel n f z t

abbrev closedH := {z : ℂ | 0 ≤ z.im}

theorem kernel_bound (hn : 0 < n) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Set.Ioi 0) ∧
      ∀ z ∈ closedH, ∀ t : ℝ, 0 < t → ‖kernel n f z t‖ ≤ B t := by
  have h (a : ℝ) (ha : ((n:ℝ)+2)/2 ≤ n-a) :
      ∃ C, ∀ z ∈ closedH, ∀ t : ℝ, 0 < t → ‖kernel n f z t‖ ≤ C * t^a := by
    obtain ⟨C, hc, hC⟩ := cusp_bound f (n-a) ha
    refine ⟨C, fun z hz t ht => ?_⟩
    have t' : t ≤ (z + t * I).im := by simpa using (show 0 ≤ z.im from hz)
    have na : 0 ≤ n - a := by linarith
    rw [kernel, norm_mul, norm_pow, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg ht.le]
    grw [hC _ (ht.trans_le t'), ← t']
    rw [Real.rpow_sub ht, Real.rpow_natCast]
    apply le_of_eq
    field_simp
  have n' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C, hC⟩ := h (-1/2) (by linarith)
  obtain ⟨D, hD⟩ := h (-2) (by linarith)
  let B (t : ℝ) := if t ≤ 1 then C * t ^ (-1/2:ℝ) else D * t ^ (-2:ℝ)
  refine ⟨B, ?_, fun z hz t ht => ?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    apply IntegrableOn.union
    · have : IntegrableOn (fun t : ℝ => t ^ (-1/2:ℝ)) (Set.Ioc 0 1) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num) |>.1
      exact (this.const_mul C).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (ite_eq_left ht.2).symm)
    · exact ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul D).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (ite_eq_right (not_le.mpr ht)).symm)
  · unfold B
    split
    · exact hC _ hz t ht
    · exact hD _ hz t ht

theorem edge_bound (hn : 0 < n) :
    ∃ C, ∀ z ∈ closedH, ‖edge n f z‖ ≤ C := by
  obtain ⟨B, iB, hB⟩ := kernel_bound f hn
  refine ⟨∫ t : ℝ in Set.Ioi 0, B t, fun z hz => ?_⟩
  rw [edge, norm_mul, norm_neg, norm_I, one_mul]
  exact norm_integral_le_of_norm_le iB ((ae_restrict_mem measurableSet_Ioi).mono (hB z hz))

omit [Γ.IsArithmetic] in
theorem kernel_continuous :
    ContinuousOn (Function.uncurry (kernel n f)) (closedH ×ˢ Set.Ioi 0) := by
  unfold kernel Function.uncurry
  refine ContinuousOn.mul ?_ (by fun_prop)
  refine (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).continuousOn.comp
    (f := fun p : ℂ × ℝ => p.1 + p.2 * I) (by fun_prop) ?_
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  simpa using add_pos_of_nonneg_of_pos (show 0 ≤ z.im from hz) (show 0 < t from ht)

theorem edge_continuousOn (hn : 0 < n) :
    ContinuousOn (edge n f) closedH := by
  obtain ⟨B, iB, hB⟩ := kernel_bound f hn
  apply continuousOn_const.mul
  refine continuousOn_of_dominated (F := kernel n f) ?_
    (fun z hz => (ae_restrict_mem measurableSet_Ioi).mono (hB z hz)) iB ?_
  · exact fun z hz => ((kernel_continuous f).comp (f := Prod.mk z) (by fun_prop)
      (fun t ht => ⟨hz, ht⟩)).aestronglyMeasurable measurableSet_Ioi
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (kernel_continuous f).comp (f := fun z => (z,t)) (by fun_prop)
        (fun z hz => ⟨hz, ht⟩)

abbrev Row := Fin 2 → ℂ

def tensor (v : Row) (b : Index n) := ∏ i, v (b i)

def eval (v : Row) (F : Index n → ℂ) := ∑ b, tensor v b * F b

theorem eval_prim (v : Row) (z : ℍ) (h : v 1 = -(v 0 * z)) :
    eval v (fun b : Index n => prim f b z) = v 0 ^ n * edge n f z := by
  have hsum (t : ℝ) : (∑ b : Index n, tensor v b * weight b (z+t*I)) =
      v 0 ^ n * (t * I)^n := by
    have e := Fintype.prod_sum (fun _ : Fin n => fun j => v j * ![(z:ℂ)+t*I, 1] j)
    simp only [prod_mul_distrib] at e
    unfold tensor weight
    rw [← e]
    simp [Fin.sum_univ_two, h, mul_add, mul_pow]
  unfold eval edge prim
  simp_rw [mul_left_comm _ (-I), ← integral_const_mul]
  rw [← integral_finsetSum _ (fun b _ => ((prim_integrable f b z).const_mul (tensor v b)).const_mul (-I))]
  congr 1
  funext t
  simp_rw [← mul_sum, mul_left_comm (tensor _ _), ← mul_sum, hsum, kernel]
  ring

def slope (z : ℂ) : Row := ![1, -z]

def coeff (γ : SL(2, ℤ)) (z : ℂ) (j : Fin 2) : ℂ :=
  γ 0 j - z * γ 1 j

def mob (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  -coeff γ z 1 / coeff γ z 0

theorem coeff_tensor (γ : SL(2, ℤ)) (z : ℂ) (b' : Index n) :
    ∑ b : Index n, tensor (slope z) b * rep γ b b' = tensor (coeff γ z) b' := by
  have h := Fintype.prod_sum (fun i j => slope z j * (γ j (b' i) : ℂ))
  simpa [tensor, coeff, sub_eq_add_neg, rep, slope, Fin.sum_univ_two, prod_mul_distrib] using h.symm

theorem mob_upper (γ : SL(2, ℤ)) (z : ℍ) :
    coeff γ z 0 ≠ 0 ∧ mob γ z = ((γ⁻¹ • z : ℍ):ℂ) := by
  have h0 : coeff γ z 0 = denom (γ⁻¹ : SL(2, ℤ)) z := by
    simp [coeff, denom, -map_inv, Matrix.adjugate_fin_two]
    ring
  have h1 : -coeff γ z 1 = num (γ⁻¹ : SL(2, ℤ)) z := by
    simp [coeff, num, -map_inv, Matrix.adjugate_fin_two]
    ring
  rw [mob, h0, h1]
  exact ⟨denom_ne_zero _ _, (coe_smul_of_det_pos (by simp) _).symm⟩

theorem edge_upper (g : CuspForm Δ ((n : ℤ) + 2))
    (γ : SL(2, ℤ)) (hg : (f : ℍ → ℂ) ∣[(n : ℤ)+2] γ = ⇑g) (z : ℍ) :
    edge n f z = coeff γ z 0 ^ n * edge n g (mob γ z) +
      eval (slope z) (cross (n := n) f g γ) := by
  obtain ⟨nz, r⟩ := mob_upper γ z
  have h1 := eval_prim f (slope z) z (by simp [slope])
  rw [show slope z 0 = 1 by rfl, one_pow, one_mul] at h1
  have h2 : coeff γ z 1 = -(coeff γ z 0 * ((γ⁻¹ • z : ℍ):ℂ)) := by
    rw [← r, mob, mul_div_cancel₀ _ nz, neg_neg]
  rw [r, ← h1, ← eval_prim g (coeff γ z) (γ⁻¹ • z) h2,
    ← sub_eq_iff_eq_add']
  unfold eval
  simp_rw [← prim_transform f g γ hg _ (γ⁻¹ • z), smul_inv_smul, mul_sub,
    sum_sub_distrib, mul_sum, ← mul_assoc]
  rw [sum_comm (f := fun b b' : Index n => tensor (slope z) b * rep γ b b' *
    prim g b' (γ⁻¹ • z : ℍ))]
  simp_rw [← sum_mul, coeff_tensor]

def ones (b : Index n) : ℕ := Fintype.card {i // b i = 1}

theorem tensor_slope (z : ℂ) (b : Index n) :
    tensor (slope z) b = (-z)^ones b := by
  have h (j : Fin 2) : slope z j = if j = 1 then -z else 1 := by fin_cases j <;> rfl
  simp [tensor, h, ← prod_filter, ones, Fintype.card_subtype]

theorem continuous_eval_slope (F : Index n → ℂ) : Continuous fun z => eval (slope z) F := by
  simp only [eval, tensor_slope]
  fun_prop

def ratCoeff (γ : SL(2, ℤ)) (x : ℚ) (j : Fin 2) : ℚ := γ 0 j - x * γ 1 j
def ratMob (γ : SL(2, ℤ)) (x : ℚ) : ℚ := -ratCoeff γ x 1 / ratCoeff γ x 0

/-- Boundary transformation law at rational points, including poles
(there the transformed term vanishes). -/
theorem edge_transform (hn : 0 < n) (g : CuspForm Δ ((n : ℤ) + 2))
    (γ : SL(2, ℤ)) (hg : (f : ℍ → ℂ) ∣[(n : ℤ)+2] γ = ⇑g) (x : ℚ) :
    edge n f x = (ratCoeff γ x 0 : ℂ) ^ n * edge n g (ratMob γ x) +
      eval (slope x) (cross (n := n) f g γ) := by
  rw [show (ratMob γ x:ℂ) = mob γ x by simp [mob, ratMob, ratCoeff, coeff],
    show (ratCoeff γ x 0:ℂ) = coeff γ x 0 by simp [ratCoeff, coeff]]
  let l := 𝓝[>] (0:ℝ)
  let z (t : ℝ) : ℂ := x + t*I
  have e : ∀ᶠ t in l, 0 < (z t).im :=
    (show ∀ᶠ t in l, 0 < t from self_mem_nhdsWithin).mono fun t ht => by simpa [z] using ht
  have e' : ∀ᶠ t in l, mob γ (z t) ∈ closedH := e.mono fun t ht => by
    have h : mob γ (z t) = _ := (mob_upper γ ⟨_, ht⟩).2
    rw [h]
    exact (im_pos _).le
  have tn : Tendsto z l (𝓝 (x:ℂ)) := by
    have h : Continuous z := by unfold z; fun_prop
    simpa [z,l,ContinuousWithinAt] using h.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  have ef : Tendsto (fun t => edge n f (z t)) l (𝓝 (edge n f x)) :=
    (edge_continuousOn f hn _ (by simp [closedH])).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tn, e.mono fun _ h => le_of_lt h⟩)
  have ec (j : Fin 2) : Tendsto (fun t => coeff γ (z t) j) l (𝓝 (coeff γ x j)) :=
    tendsto_const_nhds.sub (tn.mul tendsto_const_nhds)
  have eg : Tendsto (fun t => coeff γ (z t) 0 ^ n * edge n g (mob γ (z t))) l
      (𝓝 (coeff γ x 0 ^ n * edge n g (mob γ x))) := by
    by_cases h : coeff γ x 0 = 0
    · obtain ⟨C, hC⟩ := edge_bound g hn
      rw [h, zero_pow hn.ne', zero_mul]
      apply squeeze_zero_norm' (a := fun t => ‖coeff γ (z t) 0 ^ n‖ * C)
      · exact e'.mono fun t ht => by rw [norm_mul]; gcongr; exact hC _ ht
      · simpa [h, zero_pow hn.ne'] using ((ec 0).pow n).norm.mul_const C
    · have em : Tendsto (fun t => mob γ (z t)) l (𝓝 (mob γ x)) := (ec 1).neg.div (ec 0) h
      have hm : mob γ x ∈ closedH :=
        (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto em e'
      exact ((ec 0).pow n).mul ((edge_continuousOn g hn _ hm).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨em,e'⟩))
  exact tendsto_nhds_unique_of_eventuallyEq ef
    (eg.add (((continuous_eval_slope _).tendsto _).comp tn))
    (e.mono fun _ ht => edge_upper f g γ hg ⟨_, ht⟩)

theorem coc_perm (f : ℍ → ℂ) (γ : SL(2, ℤ)) (e : Equiv.Perm (Fin n)) (b : Index n) :
    coc f γ (b ∘ e) = coc f γ b := by
  have h (b : Index n) : weight (b ∘ e) = weight b :=
    funext fun z => Equiv.prod_comp e (fun i => ![z,1] (b i))
  have hp (b : Index n) : prim f (b ∘ e) = prim f b := by unfold prim; rw [h]
  rw [coc, coc, hp]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ (fun c => ?_)
  change _ = (∏ i, (γ (b (e i)) (c (e i)) : ℂ)) * prim f (c ∘ e) I
  rw [hp, Equiv.prod_comp e (fun i => (γ (b i) (c i) : ℂ))]

theorem eq_of_eval (F : Index n → ℂ)
    (hF : ∀ (e : Equiv.Perm (Fin n)) b, F (b ∘ e) = F b)
    (h : ∀ x : ℚ, eval (slope x) F = 0) : ∀ b, F b = 0 := by
  let P := ∑ b, Polynomial.monomial (ones b) (F b)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono ?_
    rintro _ ⟨x,rfl⟩
    simpa [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, eval, tensor_slope,
      mul_comm] using h (-x)
  have hf (b c : Index n) (hc : ones b = ones c) : F b = F c := by
    have card (b : Index n) : Fintype.card {i // b i = 0} = n - ones b := by
      have hi (j : Fin 2) : (¬j = 1) ↔ j = 0 := by fin_cases j <;> decide
      simpa only [hi, Fintype.card_fin, ones] using
        Fintype.card_subtype_compl (fun i => b i = 1)
    have eq (j : Fin 2) : Fintype.card {i // b i = j} = Fintype.card {i // c i = j} := by
      fin_cases j
      · exact (card b).trans ((congrArg (n - ·) hc).trans (card c).symm)
      · exact hc
    let e := Equiv.ofFiberEquiv (fun j => Fintype.equivOfCardEq (eq j))
    rw [← hF e c]
    congr 1
    exact (funext (Equiv.ofFiberEquiv_map _)).symm
  intro b
  let S := Finset.univ.filter fun c : Index n => ones c = ones b
  have e : (S.card : ℂ) * F b = 0 := calc
    _ = ∑ _c ∈ S, F b := by simp
    _ = ∑ c ∈ S, F c := sum_congr rfl (fun c hc => hf _ _ (mem_filter.mp hc).2.symm)
    _ = P.coeff (ones b) := by
      simp [S, P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_filter]
    _ = _ := by rw [hP]; simp
  have ns : 0 < S.card := card_pos.mpr ⟨b, by simp [S]⟩
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast ns.ne')

theorem eval_rat_map (x : ℚ) (F : Index n → ℂ) {L : Type*} [FunLike L ℂ ℂ]
    [RingHomClass L ℂ ℂ] (τ : L) :
    eval (slope x) (τ ∘ F) = τ (eval (slope x) F) := by
  simp [eval, tensor_slope]

/-- To transport the discrepancy cocycle, transport just the boundary
function at rational arguments. -/
theorem transport_of_edge (hn : 0 < n) {Λ : Subgroup SL(2, ℤ)}
    (hΛ : ∀ γ ∈ Λ, (γ : GL (Fin 2) ℝ) ∈ Γ)
    (g h : CuspForm Γ ((n : ℤ) + 2))
    (σ : Gal(ℂ/ℚ)) (a b : ℂ)
    (e : ∀ r : ℚ, σ (edge n f r) = a * edge n g r + b * conj (edge n h r)) :
    Transport σ n Λ f g h := by
  refine ⟨a,b,?_⟩
  intro γ hγ
  let F (i : Index n) := σ (coc f γ i) - (a * coc g γ i + b * conj (coc h γ i))
  refine fun i => sub_eq_zero.mp (eq_of_eval F ?_ ?_ i)
  · simp [F, coc_perm]
  intro r
  have k (f : CuspForm Γ ((n : ℤ) + 2)) :
      eval (slope r) (coc (n := n) f γ) =
      edge n f r - (ratCoeff γ r 0 : ℂ) ^ n * edge n f (ratMob γ r) := by
    nth_rw 1 [edge_transform f hn f γ
      (SlashInvariantFormClass.slash_action_eq f _ (hΛ _ hγ)) r, add_sub_cancel_left]
    rfl
  have : eval (slope r) F = eval (slope r) (σ ∘ coc (n := n) f γ) -
      (a * eval (slope r) (coc (n := n) g γ) +
        b * eval (slope r) (conj ∘ coc (n := n) h γ)) := by
    simp only [eval, F, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, Function.comp_apply]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [this, eval_rat_map, eval_rat_map, k, k, k]
  simp only [map_sub, map_mul, map_pow, map_ratCast, e]
  ring

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
