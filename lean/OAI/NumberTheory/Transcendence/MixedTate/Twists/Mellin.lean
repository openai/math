module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.MellinInput
import OAI.NumberTheory.Transcendence.MixedTate.Twists.Symbols
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.LSeries
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Fourier.ZMod

/-!
The modular-symbol formula in `cor:twists`.

1. Mellin-transform the shifted cusp form. Both ends rapidly
   decrease, by slashing at the rational cusp. Use Mathlib's
   FE-pair Mellin theorem for analytic continuation, and
   the `Rankin` bounds for convergence.
2. This gives the central value of each additive twist as a
   cusp value of the Eichler integral.
3. Finite Fourier inversion to pass to Dirichlet twists.
   Unlike the Gauss-sum version, this handles imprimitive
   characters too. Fourier coefficients are algebraic and
   parity takes the appropriate sign component for rational f.
4. `Symbols` expressed the cusp values via actual periods.
-/

noncomputable section

open UpperHalfPlane ModularGroup ModularForm
open Function.Periodic MeasureTheory Set Filter Topology Asymptotics
open scoped ComplexConjugate Real

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open MixedTate.Modular

namespace MellinProof

section Ray

local notation "k" => (2:ℤ)

def point (y : ℝ) : ℍ := ofComplex (y * Complex.I)

lemma coe_point {y : ℝ} (hy : 0 < y) : (point y : ℂ) = y * Complex.I :=
  by
    have h : 0 < (y * Complex.I).im := by simpa using hy
    rw [point,ofComplex_apply_of_im_pos h]

lemma im_point {y : ℝ} (hy : 0 < y) : (point y).im = y := by
  change Complex.im _ = y
  rw [coe_point hy]
  simp

lemma point_limit : Tendsto point atTop atImInfty :=
  tendsto_comap_iff.mpr (tendsto_id.congr' <|
    (eventually_gt_atTop 0).mono fun _ hy => (im_point hy).symm)

lemma point_cont : ContinuousOn point (Ioi 0) := by
  rw [isOpenEmbedding_coe.isInducing.continuousOn_iff]
  exact (show ContinuousOn (fun y : ℝ => y * Complex.I) (Ioi 0) by
    fun_prop).congr fun _ hy => coe_point hy

variable {g : ℍ → ℂ}

lemma ray_int (hg : Global k g) : LocallyIntegrableOn (g ∘ point) (Ioi 0) :=
  (hg.holo.continuous.comp_continuousOn point_cont).locallyIntegrableOn measurableSet_Ioi

lemma ray_top (hg : Global k g) (s : ℝ) :
    (g ∘ point) =O[atTop] (fun y : ℝ => y^s) := by
  obtain ⟨w,h⟩ := WidthOk.exists_width hg
  have hh := (WidthOk.vanishes hg).exp_decay_atImInfty h.posR h.periodic hg.holo
    (WidthOk.vanishes hg).isBoundedAtImInfty
  refine (hh.comp_tendsto point_limit).trans
    ((isLittleO_exp_neg_mul_rpow_atTop (div_pos Real.two_pi_pos h.posR) s).isBigO.congr' ?_
      EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop 0] with y hy
  dsimp only [Function.comp_apply]
  rw [im_point hy]
  ring_nf

def pair (hg : Global k g) : WeakFEPair ℂ where
  f := g ∘ point
  g := (g ∣[k] S) ∘ point
  «k» := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := ray_int hg
  hg_int := ray_int (hg.slash_SL S)
  hk := by norm_num
  hε := by norm_num
  hf_top r := by simpa using! ray_top hg r
  hg_top r := by simpa using! ray_top (hg.slash_SL S) r
  h_feq x hx := by
    change 0 < x at hx
    have he : S • point x = point (1/x) := by
      rw [modular_S_smul]
      apply UpperHalfPlane.ext
      change (- (point x : ℂ))⁻¹ = _
      rw [coe_point hx, coe_point (by positivity)]
      simp; exact mul_comm ..
    rw [Function.comp_apply,Function.comp_apply,smul_eq_mul,SL_slash_apply,he,denom_S,
      coe_point hx,zpow_neg,zpow_ofNat,mul_pow,Complex.I_sq]
    norm_num
    have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp

lemma strong (hg : Global k g) : IsStrongFEPair (pair hg) := ⟨rfl,rfl⟩

lemma entire (hg : Global k g) : Differentiable ℂ (mellin (g ∘ point)) := by
  change Differentiable ℂ (mellin (pair hg).f)
  rw [← (strong hg).Λ_eq]
  exact (strong hg).differentiable_Λ

lemma ray_integrable (hg : Global k g) : IntegrableOn (g ∘ point) (Ioi 0) := by
  change IntegrableOn (pair hg).f (Ioi 0)
  simpa [MellinConvergent] using ((strong hg).hasMellin 1).1

end Ray

local notation "R" => ((2 * π : ℝ) : ℂ)

variable {m : ℕ} [NeZero m]

section Shift

variable (f : Newform) (b : ZMod m)

section
omit [NeZero m]

def frac := (b.val : ℚ) / m

def shifted := (f : ℍ → ℂ) ∣[(2:ℤ)] Umat (frac b)

lemma shifted_global : Global 2 (shifted f b) := f.global.slash _

def shiftedL (s : ℂ) : ℂ :=
  R ^ s * (Complex.Gamma s)⁻¹ * mellin (shifted f b ∘ point) s

lemma shifted_entire : Differentiable ℂ (shiftedL f b) :=
  ((differentiable_const R |>.cpow differentiable_id fun _ => Or.inl Real.two_pi_pos).mul
    Complex.differentiable_one_div_Gamma).mul (entire (shifted_global f b))

def z (y : ℝ) : ℂ := b.val / (m:ℂ) + y * Complex.I

def up (y : ℝ) := toReal (Umat (frac b)) • point y

lemma coe_up {y : ℝ} (hy : 0 < y) : (up b y : ℂ) = z b y := by
  rw [up,smul_U,coe_point hy,add_comm]
  simp only [z,frac,Rat.cast_div,Rat.cast_natCast]

lemma up_limit : Tendsto (up b) atTop atImInfty :=
  (tendsto_smul_atImInfty (by simp [val_U])).comp point_limit

end

def shiftedCoeff (n : ℕ) := f.a n * ZMod.stdAddChar (b * (n : ZMod m))

lemma shiftedCoeff_zero : shiftedCoeff f b 0 = 0 := by simp [shiftedCoeff,f.a_zero]

lemma shifted_qsum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n => shiftedCoeff f b n * Real.exp (-(2*π*n)*y))
      ((shifted f b ∘ point) y) := by
  rw [Function.comp_apply,shifted,slash_U]
  refine (f.hasSum (up b y)).congr_fun fun n => ?_
  have e : z b y * Complex.I = b.val / (m:ℂ) * Complex.I - y := by
    rw [z,add_mul,mul_assoc,Complex.I_mul_I]
    ring
  rw [shiftedCoeff,mul_assoc,Complex.ofReal_exp,qParam,coe_up b hy,
    show b * (n : ZMod m) = ((b.val * n : ℤ) : ZMod m) by simp,
    ZMod.stdAddChar_coe,← Complex.exp_add,← Complex.exp_nat_mul]
  congr 2
  push_cast
  linear_combination -n * 2 * π * e

lemma shifted_sum (s : ℂ) (hs : 3/2 < s.re) :
    LSeriesHasSum (shiftedCoeff f b) s (shiftedL f b s) := by
  have hsum := hasSum_mellin (p := fun n : ℕ => 2*π*n)
    (a := shiftedCoeff f b) (s := s)
    (by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · exact .inl (shiftedCoeff_zero ..)
      · exact .inr (by positivity))
    (by linarith) (fun y hy => shifted_qsum f b hy)
    (by
      have ha := Rankin.lseries_summable f hs
      refine ((Summable.norm ha).div_const ((2*π)^s.re)).congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp [shiftedCoeff_zero]
      rw [Rankin.lseries_term,norm_div,Complex.norm_natCast_cpow_of_pos hn,
        Real.mul_rpow Real.two_pi_pos.le (by positivity),
        shiftedCoeff,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
      ring)
  refine (hsum.mul_left (R^s * (Complex.Gamma s)⁻¹)).congr_fun fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [shiftedCoeff_zero]
  rw [LSeries.term_def,ite_eq_right hn.ne',Complex.ofReal_mul _ n,
    Complex.mul_cpow_ofReal_nonneg Real.two_pi_pos.le (Nat.cast_nonneg n),Complex.ofReal_natCast]
  have hγ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : R^s ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff,Real.pi_ne_zero]
  field_simp

lemma ftc {F F' : ℝ → ℂ} {v w : ℂ}
    (hv : Tendsto F (𝓝[>] 0) (𝓝 v)) (hw : Tendsto F atTop (𝓝 w))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt F (F' x) x)
    (hi : IntegrableOn F' (Ioi 0)) :
    ∫ y in Ioi (0:ℝ), F' y = w - v := by
  let H := Function.update F 0 v
  have h : H 0 = v := Function.update_self ..
  have hh (x : ℝ) (hx : 0 < x) : H x = F x := Function.update_of_ne hx.ne' ..
  rw [← h]
  apply integral_Ioi_of_hasDerivAt_of_tendsto
  · rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,h]
    exact hv.congr' (eventually_nhdsWithin_of_forall (fun x hx => (hh x hx).symm))
  · exact fun x hx => (hd x hx).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono (fun z hz => hh z hz))
  · exact hi
  · exact hw.congr' ((eventually_gt_atTop 0).mono fun x hx => (hh x hx).symm)

lemma shifted_one : shiftedL f b 1 = f.J b := by
  have hv : Tendsto (f.eichler ∘ z b) (𝓝[>] 0) (𝓝 (f.J b)) := by
    simpa [Function.comp_def,z] using f.cusp_limit (M := m) b.val
  have hw : Tendsto (f.eichler ∘ z b) atTop (𝓝 0) := by
    refine ((EichlerTheory.assemblyStep.infinity f).comp (up_limit b)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp [coe_up b hy]
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt (f.eichler ∘ z b) (-R * (shifted f b ∘ point) y) y := by
    have h := EichlerTheory.assemblyStep.deriv f (up b y)
    rw [coe_up b hy] at h
    have hz : HasDerivAt (z b) Complex.I y := by
      simpa only [Complex.ofReal_one,one_mul] using!
        (((hasDerivAt_id' y).ofReal_comp.mul_const Complex.I).const_add ((b.val:ℂ) / m))
    convert! h.comp y hz using 1
    rw [Function.comp_apply,shifted,slash_U,up]
    push_cast
    linear_combination -(2*π)*(f (toReal (Umat (frac b)) • point y)) * Complex.I_sq
  have h := ftc hv hw hd ((ray_integrable (shifted_global f b)).const_mul _)
  rw [integral_const_mul] at h
  simpa [shiftedL,mellin] using h

end Shift

section DFT

variable (f : Newform) (χ : DirichletCharacter ℂ m)

def weight (b : ZMod m) : ℂ := (m:ℂ)⁻¹ * ZMod.dft χ b

lemma neg_weight (b : ZMod m) : weight χ (-b) = χ (-1) * weight χ b := by
  have e := congrFun (ZMod.dft_comp_neg χ) b
  rw [show (fun j => χ (-j)) = fun j => χ (-1) * χ j by ext; rw [← map_mul,neg_one_mul],
    ZMod.dft_const_mul] at e
  unfold weight
  rw [← e]
  ring

open Polynomial in
lemma alg_finite (x : ℂ) (s : ℕ → ZMod m) (g : ZMod m → ℂ)
    (h : ∀ n : ℕ, x^n = g (s n)) : x ∈ qbar := by
  have hs : ¬Function.Injective s :=
    fun hi => (not_finite_iff_infinite.mpr inferInstance) (Finite.of_injective s hi)
  obtain ⟨i,j,e,hne⟩ := Function.not_injective_iff.mp hs
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X^i - X^j, sub_ne_zero.mpr (fun e => hne ?_), ?_⟩
  · simpa using congrArg natDegree e
  · simp [h,e]

lemma weight_alg (b : ZMod m) : weight χ b ∈ qbar := by
  rw [weight,ZMod.dft_apply]
  refine qbar.mul_mem (qbar.inv_mem (qbar.natCast_mem _)) (qbar.sum_mem fun j _ =>
    qbar.mul_mem ?_ ?_)
  · exact alg_finite _ _ _ (fun n => (ZMod.stdAddChar.map_nsmul_eq_pow n _).symm)
  · exact alg_finite _ _ _ (fun n => (map_pow χ j n).symm)

lemma coeff_id (n : ℕ) :
    dirichlet f.a χ n = ∑ b, weight χ b * shiftedCoeff f b n := by
  have e := congrFun (ZMod.dft.symm_apply_apply χ) n
  rw [ZMod.invDFT_apply] at e
  rw [dirichlet,← e,smul_eq_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul,weight,shiftedCoeff]
  ring

lemma continues :
    IsContinuation (dirichlet f.a χ)
      (fun s => ∑ b, weight χ b * shiftedL f b s) := by
  constructor
  · exact fun z _ => (Differentiable.fun_sum (fun b _ =>
      (differentiable_const (weight χ b)).mul (shifted_entire f b))).analyticAt z
  intro s hs
  refine (hasSum_sum fun b _ => HasSum.mul_left (weight χ b)
    (show HasSum _ _ from shifted_sum f b s hs)).congr_fun fun n => ?_
  simp only [LSeries.term_def,coeff_id,Finset.sum_div,mul_div_assoc]
  by_cases h : n = 0 <;> simp [h]

lemma center_id :
    center (dirichlet f.a χ) = ∑ b, weight χ b * f.J b := by
  rw [(continues f χ).center_eq]
  simp only [shifted_one]

end DFT

section Parity

variable (f : Newform) (hQ : ∀ n, ∃ q : ℚ, f.a n = q)

include hQ

-- As in Calibration, here without GaloisTheory.
lemma conj_J (b : ZMod m) : conj (f.J b) = f.J (-b) := by
  have a (n) : conj (f.a n) = f.a n := by
    obtain ⟨q,h⟩ := hQ n
    rw [h,map_ratCast]
  have e (z : ℂ) : conj (f.eichler z) = f.eichler (-conj z) := by
    simp [Newform.eichler, Complex.conj_tsum, a, ← Complex.exp_conj, map_ofNat]
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  apply tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (f.cusp_limit b))
  simpa [Function.comp_def, e, neg_add, neg_div, add_comm] using f.cusp_limit (M := m) (-b)

lemma parity {ι : Type} (v : ι → ℂ)
    (hv : ∀ b : ZMod m, f.J b ∈ Submodule.span ℚ (range v))
    (χ : DirichletCharacter ℂ m) :
    center (dirichlet f.a χ) ∈ Submodule.span qbar
      (range fun i => v i + χ (-1) * conj (v i)) := by
  let L : ℂ →ₗ[ℚ] ℂ :=
    { toFun := fun z => z + χ (-1) * conj z
      map_add' := fun x y => by rw [map_add]; ring
      map_smul' := fun q z => by simp only [RingHom.id_apply,Rat.smul_def,map_mul,map_ratCast]; ring }
  let W := Submodule.span qbar (range fun i => L (v i))
  have incl : Submodule.span ℚ (range v) ≤ (W.restrictScalars ℚ).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (mem_range_self i)
  have e : center (dirichlet f.a χ) = 2⁻¹ * ∑ b, weight χ b * L (f.J b) := by
    rw [center_id]
    have per (b : ZMod m) : weight χ b * L (f.J b) =
        weight χ b * f.J b + weight χ (-b) * f.J (-b) := by
      dsimp [L]
      rw [conj_J f hQ,neg_weight]
      ring
    simp_rw [per,Finset.sum_add_distrib]
    rw [show (∑ b, weight χ (-b) * f.J (-b)) = _ from
      Equiv.sum_comp (Equiv.neg _) (fun b => weight χ b * f.J b)]
    ring
  rw [e]
  exact W.smul_mem (⟨_,qbar.inv_mem (show (2:ℂ) ∈ qbar from ofNat_mem _ _)⟩ : qbar) (W.sum_mem (fun b _ =>
    W.smul_mem (⟨_,weight_alg χ b⟩ : qbar) (incl (hv b))))

end Parity

end MellinProof

open MellinProof

/-- The modular-symbol formula in finite Fourier form. -/
public theorem center_dirichlet (f : Newform) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) :
    center (dirichlet f.a χ) =
      ∑ b : ZMod m, ((m:ℂ)⁻¹ * ZMod.dft χ b) * f.J b :=
  center_id f χ

public theorem MellinInput.assemblyStep : MellinInput where
  has f _ _ χ := ⟨_,continues (Weight.two f) χ⟩
  span S _ _ _ r f hM hQ v hv _ _ χ := parity (Weight.two f) hQ v
    (Symbols.J_span S r (Weight.two f) v hM hQ hv) χ

end OAI.NumberTheory.Transcendence.MixedTate.Twists
