module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import OAI.Yamabe.Uhlenbeck.HardyClifford
public import OAI.Yamabe.Uhlenbeck.LpBasic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

namespace OAI

/-! # Hardy estimate: currents, cutoff and pointwise inequality -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

namespace Yamabe.Uhlenbeck.Estimates.Hardy

section

/-!
## The weighted Hardy-Dirac inequality, pointwise algebra

The key inequality is strict in the radial Hardy term because if the
square remainder vanishes and the Dirac equation holds, the radial Dirac
symbol must kill the vector. It still works when inserting a squared norm as
weight.
-/

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {c : Fin 4 → V →L[ℝ] W}

public theorem cliff_norm (hc : Clifford c) (i : Fin 4) (v : V) : ‖c i v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa [ite_smul, ite_pow] using hc (fun j => if j = i then 1 else 0) v

public theorem cliff_inner (hc : Clifford c) (i : Fin 4) (v w : V) :
    ⟪c i v, c i w⟫ = ⟪v, w⟫ := by
  have h := norm_add_sq_real (c i v) (c i w)
  rw [← map_add, cliff_norm hc, cliff_norm hc, cliff_norm hc, norm_add_sq_real] at h
  linarith only [h]

public theorem cliff_perp (hc : Clifford c) {i j : Fin 4} (hij : i ≠ j) (v : V) :
    ⟪c i v, c j v⟫ = 0 := by
  have h := hc (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) v
  simp only [add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [norm_add_sq_real, cliff_norm hc, cliff_norm hc] at h
  simp [add_sq, ite_pow, mul_ite, Ne.symm hij, Finset.sum_add_distrib] at h
  linarith only [h]

public theorem cliff_cross (hc : Clifford c) {i j : Fin 4} (hij : i ≠ j) (v w : V) :
    ⟪c i v, c j w⟫ = -⟪c i w, c j v⟫ := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  simpa [inner_add_left, inner_add_right, cliff_perp hc hij]
    using cliff_perp hc hij (v+w)

/-- Algebraic bounds on the currents of the pointwise inequality.
`u,v,d` are squared norms of section, derivative, Dirac resp.;
`p` is the radial current (section paired with each derivative)
and `q` is the current in the divergence identity. The strict
gap 0.78 < 1 in `kato` drives our puncture estimate. -/
public structure Jet (u v d : ℝ) (p q : Fin 4 → ℝ) : Prop where
  un : 0 ≤ u
  vn : 0 ≤ v
  dn : 0 ≤ d
  radial : ∀ i, p i ^ 2 ≤ u * v
  disc : ∀ i, (p i - q i)^2 ≤ u * d
  kato : ∀ (s : ℝ) (a : Fin 4 → ℝ),
    0 ≤ s^2 * (0.99 * v + 8 * d) + ∑ i, (2*s*a i*p i + 0.78*(a i)^2*u)

omit [InnerProductSpace ℝ W] in
private theorem sum_sq (f : Fin 4 → W) : ‖∑ i, f i‖^2 ≤ 4 * ∑ i, ‖f i‖^2 :=
  (pow_le_pow_left₀ (by positivity) (norm_sum_le _ _) _).trans (by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) (fun i => ‖f i‖)))

private theorem inner_sq (u w : V) : ⟪u,w⟫^2 ≤ ‖u‖^2 * ‖w‖^2 := by
  simpa only [sq_abs, mul_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u w) 2

private theorem trace_gap (x y : W) : 0.24 * ‖x‖^2 ≤ ‖x+y‖^2/4 + 6*‖y‖^2 := by
  have h : 0 ≤ ‖x+(25:ℝ) • y‖^2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at h
  rw [norm_add_sq_real]
  linear_combination h / 100

private theorem kato_base (hc : Clifford c) (u : V) (dv : Fin 4 → V)
    (s : ℝ) (a : Fin 4 → ℝ) :
    0 ≤ s^2 * ((∑ i, ‖dv i‖^2) + 6 * ‖∑ i, c i (dv i)‖^2)
      + (∑ i, (2*s*a i*⟪u,dv i⟫ + 0.76*(a i)^2*‖u‖^2)) := by
  let x := ∑ i, a i • c i u
  let y := s • ∑ i, c i (dv i)
  let z i := a i • u + s • dv i
  have h := sum_sq (fun i => c i (z i))
  rw [show ∑ i, c i (z i) = x+y from by simp [z,x,y,Finset.sum_add_distrib,Finset.smul_sum]] at h
  simp only [cliff_norm hc] at h
  have H : 0.24 * ((∑ i, (a i)^2)* ‖u‖^2) ≤
      (∑ i, ‖z i‖^2) + 6 * ‖y‖^2 := by
    rw [← hc a u]
    linear_combination trace_gap x y + h/4
  have split (i) : ‖z i‖^2 =
      0.24*((a i)^2*‖u‖^2) + s^2*‖dv i‖^2 +
      (2*s*a i*⟪u,dv i⟫ + 0.76*(a i)^2*‖u‖^2) := by
    simp only [z, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [split, y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at H
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum] at H
  linear_combination H

public theorem mkJet (hc : Clifford c) (u : V) (dv : Fin 4 → V) :
    Jet (‖u‖^2) (∑ i, ‖dv i‖^2) (‖∑ i, c i (dv i)‖^2)
      (fun i => ⟪u,dv i⟫) (fun i => ⟪u,dv i⟫ - ⟪c i u,∑ j, c j (dv j)⟫) := by
  refine ⟨by positivity, Finset.sum_nonneg (fun _ _ => sq_nonneg _), by positivity, ?_, ?_, ?_⟩
  · intro i
    exact (inner_sq _ _).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖dv j‖) (Finset.mem_univ i)) (by positivity))
  · intro i
    rw [sub_sub_cancel]
    simpa only [cliff_norm hc] using (inner_sq (c i u) (∑ j, c j (dv j)))
  · intro s a
    have h := kato_base hc u dv (0.99*s) a
    have h' : (∑ i, (2*(0.99*s)*a i*⟪u,dv i⟫ + 0.76*(a i)^2*‖u‖^2)) ≤
        0.99 * ∑ i, (2*s*a i*⟪u,dv i⟫ + 0.78*(a i)^2*‖u‖^2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hh : 0 ≤ (a i)^2*‖u‖^2 := by positivity
      linear_combination 0.0122 * hh
    apply (mul_nonneg_iff_of_pos_left (show (0:ℝ)<0.99 by norm_num)).mp
    have hh : 0 ≤ s^2*‖∑ i, c i (dv i)‖^2 := by positivity
    linear_combination h+h'+2.0394 * hh

private def form (x y : ℝ) := 1.4*x^2 + 2*x*y - 0.78*(x+y)^2 - 0.06*y^2

private theorem form_lower {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (x y : ℝ) :
    0 ≤ form x y + 5*(y-b*x)^2 := by
  set e := y-b*x
  have h0 : 0 ≤ form x e + 5*e^2 := by
    unfold form
    linear_combination 0.22 * sq_nonneg (x+e) + 0.4 * sq_nonneg x + 3.94 * sq_nonneg e
  have h1 : 0 ≤ form x (x+e) + 5*e^2 := by
    unfold form
    linear_combination 0.2 * sq_nonneg (x-3.1*e) + 0.02 * sq_nonneg x + 2.238 * sq_nonneg e
  have := sub_nonneg.mpr b1
  rw [show y = b*x+e from by dsimp [e]; ring]
  unfold form at *
  linear_combination (1-b) * h0 + b * h1 + (0.84*b*(1-b)) * sq_nonneg x

private theorem wt_term (x p q : ℝ) {u d w dw : ℝ}
    (un : 0 ≤ u) (dn : 0 ≤ d) (disc : (p-q)^2 ≤ u*d)
    (weight : (w = 1 ∧ dw = 0) ∨ (w = u ∧ dw = 2*p)) :
    0 ≤ dw*(q+x*u) + w*(0.6*x^2*u + 3*d) := by
  rcases weight with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [zero_mul, zero_add]
    positivity
  · linear_combination
      sq_nonneg (p-3*(p-q)) / 3 + 3 * disc + 5 * sq_nonneg (p+0.6*x*w) / 3

private theorem cutoff_cost (y t p q : ℝ) {u d : ℝ}
    (un : 0 ≤ u) (dn : 0 ≤ d) (disc : (p-q)^2 ≤ u*d) :
    0 ≤ 2*t*y*(q-p) + 0.05*y^2*u + 20*t^2*d := by
  rcases eq_or_lt_of_le un with hz | hp
  · have : q-p = 0 := by
      rw [← hz, zero_mul] at disc
      rw [← neg_sub, neg_eq_zero, ← sq_eq_zero_iff]
      exact le_antisymm disc (sq_nonneg _)
    rw [this, mul_zero]
    positivity
  · apply (mul_nonneg_iff_of_pos_left hp).mp
    linear_combination 0.05 * sq_nonneg (y*u-20*t*(p-q)) + (20*t^2)*disc

private theorem slot {x y t p q u d w dw b E : ℝ}
    (un : 0 ≤ u) (dn : 0 ≤ d) (disc : (p-q)^2 ≤ u*d)
    (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (weight : (w = 1 ∧ dw = 0) ∨ (w = u ∧ dw = 2*p))
    (herr : |y - b*(t*x)| ≤ E)
    (wn : 0 ≤ w) :
    w*(2*t*(t*x+y)*p + 0.78*(t*x+y)^2*u)
      + 0.01*w*u*y^2 ≤
    (2*t*y*w + t^2*dw)*(q+x*u)
      + t^2*w*(2*x^2*u + x*(2*p))
      + (23*t^2*w*d + 5*w*u*E^2) := by
  have err : (y - b*(t*x))^2 ≤ E^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) herr _
  have h := form_lower b0 b1 (t*x) y
  unfold form at h
  linear_combination
    w * cutoff_cost y t p q un dn disc +
    (t^2) * wt_term x p q un dn disc weight +
    (w*u) * h + (5*w*u)*err

/-- Weighted Hardy-Dirac inequality. Here `x` is the radial multiplier
(position divided by radius squared), `t` the cutoff, `y` its gradient,
`w` an optional squared-norm weight, `dw` its gradient. `Q` is
the divergence of the current q, and in an application the sum of the
first two terms on the right is a divergence too. The forcing `f`
and error data are in squared units as in `Jet`. -/
public theorem estimate
    {x y p q dw : Fin 4 → ℝ} {t w u v d Q f k b E : ℝ}
    (jet : Jet u v d p q)
    (dir : d ≤ f + 10^(-6:ℤ)*v)
    (div : v ≤ Q + d + k*u)
    (wn : 0 ≤ w)
    (wt : ∀ i, (w = 1 ∧ dw i = 0) ∨ (w = u ∧ dw i = 2*p i))
    (b0 : 0 ≤ b) (b1 : b ≤ 1)
    (cutoff : ∀ i, |y i - b*(t*x i)| ≤ E) :
    0.005 * w * (t^2*v + u * ∑ i, y i ^ 2) ≤
    (∑ i, (2*t*y i*w + t^2*dw i)*(q i+x i*u)) +
    t^2*w*(Q + ∑ i, (2*x i^2*u + x i*(2*p i))) +
    101*t^2*w*f + 20*w*u*E^2 + k*(t^2*w*u) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    slot jet.un jet.dn (jet.disc i) b0 b1 (wt i) (cutoff i) wn)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  conv_rhs at h =>
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu := jet.un
  linear_combination
    h + w * jet.kato t (fun i => t*x i + y i)
      + (t^2*w)*div + (101*t^2*w)*dir
      + (0.005*w*u)*hs + (0.004899*w*t^2)*jet.vn

end

section

/-! ## Integrating a divergence inequality -/

@[expose] public def d (i : Fin 4) (f : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ f x (E4.basis i)

@[expose] public def diverg (p : Fin 4 → E4 → ℝ) (x : E4) : ℝ :=
  ∑ i, d i (p i) x

private theorem integrate_d {s K : Set E4} {f : E4 → ℝ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s)
    (hK : IsCompact K) (hKs : K ⊆ s) (hz : ∀ x ∉ K, f x = 0)
    (i : Fin 4) :
    Integrable (d i f) (volume.restrict s) ∧ (∫ x in s, d i f x) = 0 := by
  have zero (x : E4) (hx : x ∉ s) : f =ᶠ[nhds x] fun _ => 0 :=
    (hK.isClosed.isOpen_compl.eventually_mem (mt (@hKs x) hx)).mono hz
  have hc : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ s
    · exact hf.contDiffAt (hs.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (zero x hx)
  have hcpt : HasCompactSupport f :=
    .of_support_subset_isCompact hK (fun x hx => by_contra fun h => hx (hz x h))
  have hd : Integrable (d i f) := by
    exact ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hcpt.fderiv_apply ℝ (E4.basis i))
  refine ⟨hd.restrict, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [d] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (v := E4.basis i) (f := fun _ => 1) (g := f)
        (by simp)
        (by simp only [one_mul]; exact hd)
        (by simpa using hc.continuous.integrable_of_hasCompactSupport (μ := volume) hcpt)
        (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable one_ne_zero x)
  · intro x hx
    simp [d, (zero x hx).fderiv_eq]

/-- Integrate a pointwise divergence inequality, without measurability
requirements on the quantities being estimated. -/
public theorem bound_of_diverg {s K : Set E4} {f g : E4 → ℝ} {B : ℝ}
    (Z : Fin 4 → E4 → ℝ) (a : ℝ)
    (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hZ : ∀ i, ContDiffOn ℝ 1 (Z i) s)
    (hz : ∀ i, ∀ x ∉ K, Z i x = 0)
    (hg : LpBound (volume.restrict s) 1 g B)
    (hine : ∀ x ∈ s, ‖f x‖ ≤ a * diverg Z x + g x) :
    LpBound (volume.restrict s) 1 f B := by
  have h i := integrate_d hs (hZ i) hK hKs (hz i) i
  have hd : Integrable (diverg Z) (volume.restrict s) :=
    integrable_finsetSum _ fun i _ => (h i).1
  have hd0 : (∫ x in s, diverg Z x) = 0 := by
    simp only [diverg, integral_finsetSum _ (fun i _ => (h i).1), (h _).2, Finset.sum_const_zero]
  obtain ⟨m, hle, hm, hB⟩ := hg
  have hm1 := memLp_one_iff_integrable.mp hm
  let M x := a * diverg Z x + m x
  have hM : Integrable M (volume.restrict s) := (hd.const_mul a).add hm1
  have hle' : ∀ᵐ x ∂volume.restrict s, ‖f x‖ ≤ M x := by
    filter_upwards [hle, ae_restrict_mem hs.measurableSet] with x hx hx'
    exact (hine x hx').trans (add_le_add le_rfl ((le_abs_self _).trans hx))
  refine ⟨M, hle', memLp_one_iff_integrable.mpr hM, ?_⟩
  apply le_trans _ hB
  rw [lpNorm_one_eq_integral_norm hm1.1, lpNorm_one_eq_integral_norm hM.1]
  have e : (fun x => ‖M x‖) =ᵐ[volume.restrict s] M :=
    hle'.mono fun _ hx => Real.norm_of_nonneg ((norm_nonneg _).trans hx)
  rw [integral_congr_ae e]
  dsimp [M]
  rw [integral_add (hd.const_mul a) hm1, integral_const_mul, hd0, mul_zero, zero_add]
  exact integral_mono hm1 hm1.norm fun _ => le_abs_self _

public section

variable {i : Fin 4} {f g : E4 → ℝ} {x : E4}

lemma dat {s : Set E4} (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ 1 f s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero

lemma d_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    d i (fun x => f x + g x) x = d i f x + d i g x := by
  simp [d, fderiv_fun_add hf hg]

lemma d_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    d i (fun x => f x * g x) x = d i f x * g x + f x * d i g x := by
  simp [d, fderiv_fun_mul hf hg]
  ring

lemma d_sq (hf : DifferentiableAt ℝ f x) :
    d i (fun x => f x ^ 2) x = 2 * f x * d i f x := by
  simp [d, fderiv_fun_pow _ hf]

lemma d_sum {a : Fin 4 → E4 → ℝ} (ha : ∀ j, DifferentiableAt ℝ (a j) x) :
    d i (fun x => ∑ j, a j x) x = ∑ j, d i (a j) x := by
  simp [d, fderiv_fun_sum (fun j _ => ha j)]

lemma d_le : |d i f x| ≤ ‖fderiv ℝ f x‖ := by
  simpa [d] using (fderiv ℝ f x).le_opNorm (E4.basis i)

lemma fderiv_eq (f : E4 → ℝ) (x v : E4) :
    fderiv ℝ f x v = ∑ i, d i f x * v i := by
  conv_lhs => rw [← E4.sum_smul_basis v, map_sum]
  simp [d, mul_comm]

lemma fderiv_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |d i f x| ≤ C) :
    ‖fderiv ℝ f x‖ ≤ 4 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, C * ‖v‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (h i) (Rn.norm_apply_le v i) (norm_nonneg _) hC
    _ = 4 * C * ‖v‖ := by simp [mul_assoc]

end

end

section

/-! ## Radial cutoff with derivative control -/

/-- Radial vector field. -/
@[expose] public def radial (i : Fin 4) (x : E4) : ℝ := x i / ‖x‖^2

public structure Cutoff (r E : ℝ) (φ : E4 → ℝ) : Prop where
  reg : ContDiffOn ℝ 1 φ (region true r)
  sup : ∀ x, |φ x| ≤ 1
  support : ∃ K, IsCompact K ∧ K ⊆ region true r ∧ ∀ x ∉ K, φ x = 0
  grad : ∀ x ∈ region true r, ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
    ∀ i, |d i φ x - b * (φ x * radial i x)| ≤ E

private lemma radial_cd {x : E4} (hx : x ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 1 (radial i) x :=
  (E4.proj i).contDiff.contDiffAt.div (contDiff_norm_sq ℝ).contDiffAt (by positivity)

public lemma radial_reg (r : ℝ) (i : Fin 4) :
    ContDiffOn ℝ 1 (radial i) (region true r) :=
  fun _ hx => (radial_cd (hx.2 rfl) i).contDiffWithinAt

private lemma d_norm_sq (x : E4) (i : Fin 4) :
    d i (fun y => ‖y‖^2) x = 2 * x i := by
  simp [d, fderiv_norm_sq_apply]

private lemma d_radial {x : E4} (hx : x ≠ 0) (i : Fin 4) :
    d i (radial i) x = (1 / ‖x‖^2) - 2 * (radial i x)^2 := by
  have e : (fun x : E4 => radial i x * ‖x‖^2) = (E4.proj i : E4 → ℝ) := by
    ext y
    by_cases hy : y = 0
    · simp [hy]
    simp [radial, div_mul_cancel₀ _ (show ‖y‖^2 ≠ 0 from by positivity)]
  have h := congrArg (fun f => d i f x) e
  rw [d_mul ((radial_cd hx i).differentiableAt one_ne_zero)
    ((contDiff_norm_sq ℝ).differentiable one_ne_zero x), d_norm_sq] at h
  conv_rhs at h => simp [d]
  apply mul_right_cancel₀ (show ‖x‖^2 ≠ 0 from by positivity)
  rw [eq_sub_of_add_eq h]
  unfold radial
  field_simp

public lemma diverg_radial {x : E4} (hx : x ≠ 0) :
    (∑ i, d i (radial i) x) = ∑ i, 2 * (radial i x)^2 := by
  simp only [d_radial hx, Finset.sum_sub_distrib, ← Finset.mul_sum, radial,
    div_pow, ← Finset.sum_div, ← E4.norm_sq_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

private lemma norm_diff {x : E4} (hx : x ≠ 0) : DifferentiableAt ℝ norm x :=
  (contDiffAt_norm ℝ hx).differentiableAt one_ne_zero

private lemma d_norm {x : E4} (hx : x ≠ 0) (i : Fin 4) :
    d i norm x = x i / ‖x‖ := by
  have h := d_norm_sq x i
  rw [d_sq (norm_diff hx)] at h
  rw [eq_div_iff (by positivity : ‖x‖ ≠ 0)]
  linarith only [h]

private lemma d_comp {x : E4} (hx : x ≠ 0) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' ‖x‖) (i : Fin 4) :
    d i (fun x => f ‖x‖) x = f' * (x i / ‖x‖) := by
  rw [← d_norm hx]
  change d i (f ∘ norm) x = _
  simp [d, (hf.comp_hasFDerivAt x (norm_diff hx).hasFDerivAt).fderiv]

private def frac (δ t : ℝ) := t / (δ + t)

private def bump (ψ : ContDiffBump (0 : ℝ)) (δ t : ℝ) :=
  frac δ t * (ψ (δ * Real.log t) * ψ t)

variable {δ t : ℝ} (ψ : ContDiffBump (0 : ℝ))

private lemma frac_bound (hδ : 0 < δ) (ht : 0 ≤ t) :
    0 ≤ frac δ t ∧ frac δ t ≤ 1 :=
  ⟨by unfold frac; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private lemma bump_bound (hδ : 0 < δ) (ht : 0 ≤ t) : |bump ψ δ t| ≤ 1 := by
  obtain ⟨h0,h1⟩ := frac_bound hδ ht
  rw [bump, abs_of_nonneg (mul_nonneg h0 (mul_nonneg ψ.nonneg ψ.nonneg))]
  exact (mul_le_of_le_one_left (mul_nonneg ψ.nonneg ψ.nonneg) h1).trans
    ((mul_le_of_le_one_left ψ.nonneg ψ.le_one).trans ψ.le_one)

private lemma psi_cd : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff (n := 1)

private lemma bump_cd (hδ : 0 < δ) (ht : 0 < t) : ContDiffAt ℝ 1 (bump ψ δ) t := by
  unfold bump frac
  have := psi_cd ψ
  fun_prop (disch := positivity)

private lemma bump_deriv (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (bump ψ δ)
      (frac t δ * (bump ψ δ t / t) +
        (frac t δ * ψ t * deriv ψ (δ * Real.log t)
          + frac δ t * ψ (δ * Real.log t) * deriv ψ t)) t := by
  have hp x := ((psi_cd ψ).differentiable one_ne_zero x).hasDerivAt
  have hlog := (hp _).comp t ((Real.hasDerivAt_log ht.ne').const_mul δ)
  have hid := hasDerivAt_id' t
  have hfrac := hid.div (hid.const_add δ) (by dsimp; positivity)
  refine (hfrac.mul (hlog.mul (hp t))).congr_deriv ?_
  simp only [bump, frac, Pi.mul_apply, Pi.div_apply, Function.comp_apply, add_comm t δ]
  field_simp
  ring

private lemma grad (hδ : 0 < δ) {x : E4} (hx : x ≠ 0)
    {B : ℝ} (hB : ∀ t, ‖deriv ψ t‖ ≤ B) (i : Fin 4) :
    |d i (fun x => bump ψ δ ‖x‖) x -
        frac ‖x‖ δ * (bump ψ δ ‖x‖ * radial i x)| ≤ B+B := by
  have hpos := norm_pos_iff.mpr hx
  rw [d_comp hx (bump_deriv ψ hδ hpos), add_mul]
  rw [show frac ‖x‖ δ * (bump ψ δ ‖x‖ / ‖x‖) * (x i / ‖x‖) =
    frac ‖x‖ δ * (bump ψ δ ‖x‖ * radial i x) from by unfold radial; ring]
  rw [add_sub_cancel_left, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
  · rw [abs_div, abs_norm, div_le_one hpos]
    exact Rn.norm_apply_le x i
  refine (abs_add_le _ _).trans ?_
  have bd (a b t y : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
      |frac a b * ψ t * deriv ψ y| ≤ B := by
    obtain ⟨h0,h1⟩ := frac_bound ha hb
    rw [abs_mul, abs_of_nonneg (mul_nonneg h0 ψ.nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left ψ.nonneg h1).trans ψ.le_one)).trans (hB _)
  exact add_le_add (bd _ _ _ _ hpos hδ.le) (bd _ _ _ _ hδ hpos.le)

private lemma cut_ok (hδ : 0 < δ) {B r : ℝ}
    (hB : ∀ t, ‖deriv ψ t‖ ≤ B) (hr : ψ.rOut < r) :
    Cutoff r (B+B) fun x => bump ψ δ ‖x‖ where
  reg x hx :=
    ((bump_cd ψ hδ (norm_pos_iff.mpr (hx.2 rfl))).comp x
      (contDiffAt_norm ℝ (hx.2 rfl))).contDiffWithinAt
  sup x := bump_bound ψ hδ (norm_nonneg _)
  grad x hx :=
    have h := frac_bound (norm_pos_iff.mpr (hx.2 rfl)) hδ.le
    ⟨_, h.1, h.2, grad ψ hδ (hx.2 rfl) hB⟩
  support := by
    let L := Real.exp (-ψ.rOut / δ)
    refine ⟨Metric.closedBall 0 ψ.rOut ∩ {x | L ≤ ‖x‖},
      (isCompact_closedBall ..).inter_right
        (isClosed_le continuous_const continuous_norm), ?_, ?_⟩
    · intro x hx
      exact ⟨(mem_closedBall_zero_iff.mp hx.1).trans_lt hr, fun _ =>
        norm_pos_iff.mp ((Real.exp_pos _).trans_le hx.2)⟩
    · intro x hx
      by_cases hz : x = 0
      · simp [hz, bump, frac]
      unfold bump
      by_cases ht : ‖x‖ ≤ ψ.rOut
      · have lt : ‖x‖ < L :=
          lt_of_not_ge fun ge => hx ⟨mem_closedBall_zero_iff.mpr ht, ge⟩
        have neg := (lt_div_iff₀' hδ).mp
          ((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)).mpr lt)
        have vanish : ψ (δ * Real.log ‖x‖) = 0 := by
          apply ψ.zero_of_le_dist
          rw [Real.dist_eq, sub_zero]
          linarith only [neg, neg_le_abs (δ * Real.log ‖x‖)]
        rw [vanish, zero_mul, mul_zero]
      · have vanish : ψ ‖x‖ = 0 :=
          ψ.zero_of_le_dist (by simpa using (lt_of_not_ge ht).le)
        rw [vanish, mul_zero, mul_zero]

/-- The derivative error bound is independent of the test compact. -/
public lemma cutoffs {s r : ℝ} (hs : 0 < s) (hr : s < r) :
    ∃ E : ℝ, ∀ K : Set E4, IsCompact K → K ⊆ region true s →
      ∃ φ, Cutoff r E φ ∧ ∀ x ∈ K, 1/2 ≤ φ x := by
  obtain ⟨t, hst, htr⟩ := exists_between hr
  let ψ : ContDiffBump (0 : ℝ) := ⟨s, t, hs, hst⟩
  obtain ⟨B, hB⟩ := ψ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((psi_cd ψ).continuous_deriv le_rfl)
  refine ⟨B+B, fun K hK hKs => ?_⟩
  have h0 : (0:E4) ∈ Kᶜ := fun h => (hKs h).2 rfl rfl
  obtain ⟨l, hl, hlK⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl _ h0
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.continuousOn.log (fun x hx => norm_ne_zero_iff.mpr ((hKs hx).2 rfl)))
  let δ := min l (s / (|M|+1))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨_, cut_ok ψ hδ hB htr, ?_⟩
  intro x hx
  have lb : δ ≤ ‖x‖ := (min_le_left ..).trans (le_of_not_gt
    (fun h => hlK (mem_ball_zero_iff.mpr h) hx))
  have logs : ‖δ * Real.log ‖x‖‖ ≤ s := by
    rw [norm_mul, Real.norm_of_nonneg hδ.le]
    calc
      _ ≤ δ * (|M|+1) := mul_le_mul_of_nonneg_left
        ((hM x hx).trans (by linarith only [le_abs_self M])) hδ.le
      _ ≤ s := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have norm : ‖‖x‖‖ ≤ s := by simpa using (hKs hx).1.le
  rw [bump, ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr logs),
    ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr norm),
    one_mul, mul_one, frac, le_div_iff₀ (by positivity)]
  linarith only [lb]

end

section

/-! ## Applying the Hardy algebra to fields on a punctured ball -/

variable {r E : ℝ} {φ w u v f k : E4 → ℝ} {q : Fin 4 → E4 → ℝ}

/-- Abstract scalar assumptions behind the Hardy estimate. Everything
is on the scale of squared norms: `u` squared section, `v` squared
derivative, `f` squared forcing, `k` curvature bound. Also useful in
other settings, e.g. when `u` constant, as a standard Caccioppoli
estimate. No measurability required on `v,f,k`. -/
public structure Currents (r : ℝ) (q : Fin 4 → E4 → ℝ) (u v f k : E4 → ℝ) : Prop where
  reg : ContDiffOn ℝ 1 u (region true r)
  regq : ∀ i, ContDiffOn ℝ 1 (q i) (region true r)
  data : ∀ x ∈ region true r, ∃ D : ℝ, ∃ p : Fin 4 → ℝ,
    Jet (u x) (v x) D p (fun i => q i x) ∧
    (∀ i, d i u x = 2 * p i) ∧
    D ≤ f x + 10^(-6:ℤ) * v x ∧
    v x ≤ diverg q x + D + k x * u x

@[expose] public def Weight (w u : E4 → ℝ) : Prop :=
  w = (fun _ => 1) ∨ w = u

@[expose] public def density (φ w u : E4 → ℝ) (x : E4) :=
  φ x ^ 2 * w x * u x

@[expose] public def energy (φ w u v : E4 → ℝ) (x : E4) :=
  w x * (φ x ^ 2 * v x + u x * ∑ i, d i φ x ^ 2)

public def test (φ w u : E4 → ℝ) (q : Fin 4 → E4 → ℝ) (i : Fin 4) (x : E4) :=
  (φ x ^ 2 * w x) * (q i x + radial i x * u x)

namespace Currents

variable (h : Currents r q u v f k) (hw : Weight w u) (hc : Cutoff r E φ)
  {x : E4}

include h

public lemma un (hx : x ∈ region true r) : 0 ≤ u x := by
  obtain ⟨_,_,jet,_⟩ := h.data x hx
  exact jet.un

public lemma vn (hx : x ∈ region true r) : 0 ≤ v x := by
  obtain ⟨_,_,jet,_⟩ := h.data x hx
  exact jet.vn

include hw

public lemma wn (hx : x ∈ region true r) : 0 ≤ w x := by
  rcases hw with rfl | rfl
  · exact zero_le_one
  · exact h.un hx

public lemma density_nn (hx : x ∈ region true r) : 0 ≤ density φ w u x :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (h.wn hw hx)) (h.un hx)

public lemma energy_nn (hx : x ∈ region true r) : 0 ≤ energy φ w u v x :=
  mul_nonneg (h.wn hw hx) (add_nonneg (mul_nonneg (sq_nonneg _) (h.vn hx))
    (mul_nonneg (h.un hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

private lemma regw : ContDiffOn ℝ 1 w (region true r) := by
  rcases hw with rfl | rfl
  · exact contDiffOn_const
  · exact h.reg

include hc

public lemma density_reg : ContDiffOn ℝ 1 (density φ w u) (region true r) :=
  ((hc.reg.pow 2).mul (h.regw hw)).mul h.reg

public lemma test_reg (i : Fin 4) : ContDiffOn ℝ 1 (test φ w u q i) (region true r) :=
  ((hc.reg.pow 2).mul (h.regw hw)).mul ((h.regq i).add ((radial_reg r i).mul h.reg))

omit h hw hc in
public lemma test_zero (i : Fin 4) (hz : φ x = 0) : test φ w u q i x = 0 := by
  simp [test, hz]

private lemma test_diverg (hx : x ∈ region true r) :
    diverg (test φ w u q) x =
      (∑ i, (2 * φ x * d i φ x * w x + φ x ^ 2 * d i w x) *
        (q i x + radial i x * u x)) +
      φ x ^ 2 * w x * (diverg q x + ∑ i,
        (2 * radial i x ^ 2 * u x + radial i x * d i u x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← diverg_radial (hx.2 rfl),
    Finset.sum_mul, ← Finset.sum_add_distrib]
  unfold diverg
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := isOpen_region true r
  have dφ := dat hs hx hc.reg
  have dw := dat hs hx (h.regw hw)
  have dq := dat hs hx (h.regq i)
  have dr := dat hs hx (radial_reg r i)
  have du := dat hs hx h.reg
  unfold test
  rw [d_mul (((dφ.fun_pow 2).fun_mul dw)) (dq.fun_add (dr.fun_mul du)),
    d_mul (dφ.fun_pow 2) dw, d_sq dφ, d_add dq (dr.fun_mul du), d_mul dr du]

omit h hc in
private lemma weight {i : Fin 4} {p : ℝ} (hp : d i u x = 2*p) :
    (w x = 1 ∧ d i w x = 0) ∨ (w x = u x ∧ d i w x = 2*p) := by
  rcases hw with rfl | rfl
  · left; simp [d]
  · exact .inr ⟨rfl,hp⟩

public lemma energy_le (hx : x ∈ region true r) :
    ‖energy φ w u v x‖ ≤
    200 * diverg (test φ w u q) x +
    (20200 * ‖w x * f x‖ + (4000 * E^2) * (w x * u x) +
      200 * (k x * density φ w u x)) := by
  obtain ⟨D,p,jet,due,dir,div⟩ := h.data x hx
  obtain ⟨b,h0,h1,grad⟩ := hc.grad x hx
  rw [Real.norm_of_nonneg (h.energy_nn hw hx), h.test_diverg hw hc hx]
  simp only [due]
  have main := estimate (dw := fun i => d i w x) jet dir div
    (h.wn hw hx) (fun i => weight hw (due i)) h0 h1 grad
  have cut : φ x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hc.sup x) 2
  have ff : φ x ^ 2 * (w x * f x) ≤ ‖w x * f x‖ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) cut)
  unfold energy density
  linear_combination 200 * main + 20200 * ff

omit h hc hw in
private lemma grad_sq {a p b w dw : ℝ} (t y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p^2 ≤ a*b)
    (weight : (w = 1 ∧ dw = 0) ∨ (w = a ∧ dw = 2*p)) :
    ((2*t*y*w + t^2*dw)*a + t^2*w*(2*p))^2 ≤
    (t^2*w*a) * (64 * (w * (t^2*b + a*y^2))) := by
  have p4 : (dw*a + w*(2*p))^2 ≤ 16*w^2*a*b := by
    rcases weight with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · linear_combination 16*hp + 12*sq_nonneg p
    · linear_combination 16*w^2*hp
  have rem : 0 ≤ t^4*w^2*a*b := by positivity
  linear_combination
    sq_nonneg (2*t*y*w*a - t^2*(dw*a + w*(2*p))) +
    (2*t^4)*p4 + 32*rem + 56*sq_nonneg (t*y*w*a)

public lemma density_grad (hx : x ∈ region true r) :
    ‖fderiv ℝ (density φ w u) x‖ ≤
    √(density φ w u x) * (32 * √(energy φ w u v x)) := by
  obtain ⟨_,_,jet,due,_⟩ := h.data x hx
  rw [show (32:ℝ) = 4*8 by norm_num, mul_assoc (4:ℝ), mul_left_comm _ (4:ℝ)]
  refine fderiv_le (by positivity) ?_
  intro i
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (h.density_nn hw hx),
    Real.sq_sqrt (h.energy_nn hw hx), show (8:ℝ)^2 = 64 by norm_num]
  have hs := isOpen_region true r
  have dφ := dat hs hx hc.reg
  have dw := dat hs hx (h.regw hw)
  have du := dat hs hx h.reg
  unfold density energy
  rw [d_mul ((dφ.fun_pow 2).fun_mul dw) du, d_mul (dφ.fun_pow 2) dw,
    d_sq dφ, due i]
  refine (grad_sq _ _ jet.un jet.vn (jet.radial i) (weight hw (due i))).trans ?_
  have := h.wn hw hx
  have := jet.un
  gcongr
  exact Finset.single_le_sum (fun j _ => sq_nonneg (d j φ x)) (Finset.mem_univ i)

end Currents

end

end Yamabe.Uhlenbeck.Estimates.Hardy

end

end OAI
