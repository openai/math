module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Periodic solutions to the boundary Hecke equations

Elementary fact used in the transport of Eichler integrals. We pass through
a pointwise version testable on rational arguments, and verify the usual
Fourier recursion is equivalent.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory AddCircle
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler

abbrev Wave := C(UnitAddCircle,ℂ)

def point (x : ℚ) := ((x : ℝ) : UnitAddCircle)

theorem wave_integrable (F : Wave) : Integrable F haarAddCircle :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- Fourier mode functional on continuous periodic functions. -/
def mode (k : ℤ) : Wave →L[ℂ] ℂ :=
  LinearMap.mkContinuous
  { toFun := fun F => fourierCoeff F k
    map_add' := fun F G => congrFun
      (fourierCoeff.add (wave_integrable F) (wave_integrable G)) k
    map_smul' := fun c F => fourierCoeff.const_smul F c k } 1 (by
    intro F
    change ‖fourierCoeff F k‖ ≤ _
    rw [one_mul, fourierCoeff]
    simpa using! (norm_integral_le_of_norm_le
      (integrable_const (μ := haarAddCircle) ‖F‖)
      (f := fun x => fourier (-k) x • F x)
      (ae_of_all _ fun x => by simpa using F.norm_coe_le_norm x)))

theorem mode_fourier (k m : ℤ) : mode k (fourier m) = if k = m then 1 else 0 := by
  change fourierCoeff _ _ = _
  rw [fourierCoeff_fourier, Pi.single_apply]

theorem mode_zero (F : Wave) (h : ∀ k, mode k F = 0) : F = 0 := by
  have h' : fourierCoeff F = fun _ => 0 := funext h
  have s : Summable (fourierCoeff F) := by rw [h']; exact summable_zero
  have := hasSum_fourier_series_of_summable s
  have e : (fun i => fourierCoeff F i • fourier i : ℤ → Wave) = fun _ => 0 := by
    funext i
    rw [h']
    exact zero_smul ℂ (fourier i : Wave)
  rw [e] at this
  exact this.unique hasSum_zero

theorem mode_extCLM (f g : Wave →L[ℂ] ℂ) (h : ∀ m : ℤ, f (fourier m) = g (fourier m)) : f = g := by
  apply ContinuousLinearMap.ext_on (s := Set.range fourier)
  · exact Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top
  · rintro _ ⟨m,rfl⟩; exact h m

def shift (x : UnitAddCircle) : Wave →L[ℂ] Wave :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun y => y + x, by fun_prop⟩

def pull (p : ℕ) : Wave →L[ℂ] Wave :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun y => p • y, by fun_prop⟩

theorem mode_shift (k : ℤ) (x : UnitAddCircle) (F : Wave) :
    mode k (shift x F) = fourier k x * mode k F := by
  have h : (mode k).comp (shift x) = fourier k x • mode k := by
    apply mode_extCLM
    intro m
    have e : shift x (fourier m) = fourier m x • fourier m := by
      ext y : 1
      change fourier m (y + x) = fourier m x * fourier m y
      simp [smul_add, toCircle_add, mul_comm]
    rw [ContinuousLinearMap.comp_apply, e, map_smul, smul_apply, mode_fourier]
    split
    · subst k; rfl
    · simp
  exact DFunLike.congr_fun h F

theorem pull_fourier (p : ℕ) (m : ℤ) : pull p (fourier m) = fourier ((p:ℤ)*m) := by
  ext y : 1
  change fourier m (p • y) = fourier _ y
  rw [fourier_apply, fourier_apply, mul_comm, mul_smul, natCast_zsmul]

theorem mode_pull {p : ℕ} (hp : 0 < p) (k : ℤ) (F : Wave) :
    mode k (pull p F) = if (p:ℤ) ∣ k then mode (k/p) F else 0 := by
  split
  next h =>
    have he : (mode k).comp (pull p) = mode (k/p) := by
      refine mode_extCLM _ _ (fun m => ?_)
      rw [ContinuousLinearMap.comp_apply, pull_fourier, mode_fourier, mode_fourier]
      simp only [Int.ediv_eq_iff_eq_mul_right (by positivity) h, mul_comm]
    exact DFunLike.congr_fun he F
  next h =>
    have he : (mode k).comp (pull p) = 0 := by
      refine mode_extCLM _ _ (fun m => ?_)
      rw [ContinuousLinearMap.comp_apply, pull_fourier, mode_fourier, ite_eq_right]
      · rfl
      · exact fun e => h ⟨m,e⟩
    exact DFunLike.congr_fun he F

theorem mode_pull_mul {p : ℕ} (hp : 0 < p) (k : ℤ) (F : Wave) :
    mode ((p:ℤ)*k) (pull p F) = mode k F := by
  rw [mode_pull hp, ite_eq_left (dvd_mul_right ..), Int.mul_ediv_cancel_left _ (by positivity)]

theorem point_add (x y : ℚ) : point (x+y) = point x + point y := by simp [point]

theorem point_nat (p : ℕ) (x : ℚ) : point (p*x) = p • point x := by
  induction p with
  | zero => simp [point]
  | succ p ih => rw [Nat.cast_succ, add_mul, point_add, ih, one_mul, succ_nsmul]

theorem dense_point : DenseRange point :=
  (QuotientAddGroup.mk'_surjective _).denseRange.comp Rat.denseRange_cast
    (AddCircle.continuous_mk' _)

open Finset

/-- Sum over translations by multiples of `1/p`. -/
def project (p : ℕ) (F : Wave) : Wave :=
  ∑ j ∈ range p, shift (point (j/p : ℚ)) F

private theorem fourier_kernel {p : ℕ} (hp : 0 < p) (k : ℤ) :
    fourier k (point (1/p)) = 1 ↔ (p:ℤ) ∣ k := by
  have ord : addOrderOf (point (1/p)) = p := by
    simpa [point] using
      addOrderOf_div_of_gcd_eq_one (p := (1:ℝ)) hp (Nat.gcd_one_left p)
  rw [fourier_apply]
  conv_rhs => rw [← ord, addOrderOf_dvd_iff_zsmul_eq_zero]
  rw [← (injective_toCircle (by norm_num : (1:ℝ) ≠ 0)).eq_iff]
  simp
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem fourier_kernel_pow (p j : ℕ) (k : ℤ) :
    fourier k (point (j/p : ℚ)) = fourier k (point (1/p)) ^ j := by
  induction j with
  | zero => simp [point]
  | succ j ih =>
    rw [pow_succ, ← ih, Nat.cast_succ, add_div, point_add]
    simp [smul_add, toCircle_add]

theorem mode_project {p : ℕ} (hp : 0 < p) (k : ℤ) (F : Wave) :
    mode k (project p F) = if (p:ℤ) ∣ k then (p:ℂ) * mode k F else 0 := by
  rw [project, map_sum]
  simp_rw [mode_shift, fourier_kernel_pow, ← sum_mul]
  split
  next h => rw [(fourier_kernel hp k).mpr h]; simp
  next h =>
    rw [geom_sum_eq ((fourier_kernel hp k).not.mpr h), ← fourier_kernel_pow,
      div_self (by positivity), show point 1 = 0 by
        rw [point, Rat.cast_one]; exact coe_period _, fourier_eval_zero, sub_self, zero_div, zero_mul]

theorem project_zero {p : ℕ} (hp : 0 < p) (F : Wave) :
    project p F = 0 ↔ ∀ k, mode ((p:ℤ)*k) F = 0 := by
  constructor
  · intro h k
    have e := mode_project hp ((p:ℤ)*k) F
    rw [h, map_zero, ite_eq_left (dvd_mul_right ..)] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne')
  · refine fun h => mode_zero _ fun k => ?_
    rw [mode_project hp]; split
    · next d => obtain ⟨k,rfl⟩ := d; rw [h, mul_zero]
    · rfl

/-- Fourier-side Hecke recursion for the weight `-n` boundary. -/
def Recurs (n : ℕ) (a ε : ℕ → ℂ) (F : Wave) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ k : ℤ,
    a p * mode k F =
      (p:ℂ)^(n+1) * mode ((p:ℤ)*k) F +
        ε p * (if (p:ℤ) ∣ k then mode (k/p) F else 0)

def defect (n : ℕ) (a ε : ℕ → ℂ) (p : ℕ) (F : Wave) :=
  project p (a p • pull p F -
    ((p:ℂ)^(n+1) • F + ε p • pull p (pull p F)))

theorem recurs_iff (n : ℕ) (a ε : ℕ → ℂ) (F : Wave) :
    Recurs n a ε F ↔ ∀ p : ℕ, p.Prime → defect n a ε p F = 0 := by
  unfold Recurs defect
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [project_zero hp.pos]
  simp only [map_sub, map_add, map_smul, mode_pull_mul hp.pos, smul_eq_mul, sub_eq_zero]
  simp_rw [mode_pull hp.pos]

theorem Recurs.transport {n : ℕ} {a ε : ℕ → ℂ} {F : Wave} (h : Recurs n a ε F)
    {L : Type*} [FunLike L ℂ ℂ] [RingHomClass L ℂ ℂ] (σ : L)
    (G : Wave) (hG : ∀ x : ℚ, σ (F (point x)) = G (point x)) :
    Recurs n (σ ∘ a) (σ ∘ ε) G := by
  rw [recurs_iff] at h ⊢
  intro p hp
  apply ContinuousMap.coe_injective
  refine dense_point.equalizer (map_continuous _) (map_continuous _) (funext fun x => ?_)
  change defect _ _ _ _ G (point x) = 0
  have d : σ (defect n a ε p F (point x)) = 0 := by rw [h p hp]; exact map_zero _
  have shift_app (y : UnitAddCircle) (F : Wave) (z) : shift y F z = F (z+y) := rfl
  have pull_app (F : Wave) (z) : pull p F z = F (p • z) := rfl
  simpa only [defect, project, ContinuousMap.sum_apply, shift_app, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, pull_app, ← point_add, ← point_nat,
    smul_eq_mul, map_sum, map_sub, map_add, map_mul, map_pow, map_natCast, hG,
    Function.comp_apply] using d

variable {n : ℕ} {a ε : ℕ → ℂ} {F G : Wave}

theorem Recurs.add (hF : Recurs n a ε F) (hG : Recurs n a ε G) : Recurs n a ε (F+G) := by
  intro p hp k
  simp only [map_add]
  rw [mul_add, hF p hp, hG p hp]
  split <;> ring

theorem Recurs.smul (hF : Recurs n a ε F) (z : ℂ) : Recurs n a ε (z • F) := by
  intro p hp k
  simp only [map_smul, smul_eq_mul]
  rw [mul_left_comm, hF p hp]
  split <;> ring

theorem Recurs.ext (hF : Recurs n a ε F) (hG : Recurs n a ε G)
    (h0 : ∃ p : ℕ, p.Prime ∧ a p ≠ (p:ℂ)^(n+1) + ε p)
    (h1 : mode 1 F = mode 1 G) (hm : mode (-1) F = mode (-1) G) : F = G := by
  let H := F + (-1:ℂ) • G
  have hH : Recurs n a ε H := hF.add (hG.smul _)
  suffices H = 0 by
    ext x : 1
    have e : F x + (-1) * G x = 0 := DFunLike.congr_fun this x
    rwa [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at e
  refine mode_zero _ (fun k => ?_)
  induction hn : k.natAbs using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rw [← hn] at ih
    by_cases hz : k = 0
    · subst k
      obtain ⟨p,hp,ne⟩ := h0
      have e := hH p hp 0
      rw [ite_eq_left (dvd_zero _), mul_zero, Int.zero_ediv, ← add_mul] at e
      exact not_ne_iff.mp (fun nz => ne (mul_right_cancel₀ nz e))
    by_cases hu : k.natAbs = 1
    · rcases (show k = 1 ∨ k = -1 by omega) with e | e <;> simp [e, H, h1, hm]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd hu
    obtain ⟨j, rfl⟩ : (p:ℤ) ∣ k := by
      have : (p:ℤ) ∣ (k.natAbs : ℤ) := by exact_mod_cast d
      simpa using this
    have hj : j.natAbs < ((p:ℤ) * j).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr (right_ne_zero_of_mul hz)) hp.one_lt
    have e := hH p hp j
    have tail : (if (p:ℤ) ∣ j then mode (j/p) H else 0) = 0 := by
      split
      · next d =>
          refine ih _ (lt_of_le_of_lt ?_ hj) _ rfl
          have := congrArg Int.natAbs (Int.ediv_mul_cancel d)
          rw [Int.natAbs_mul, Int.natAbs_natCast] at this
          exact (Nat.le_mul_of_pos_right _ hp.pos).trans (le_of_eq this)
      · rfl
    rw [tail, ih _ hj _ rfl, mul_zero, mul_zero, add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))

open Filter Topology

theorem mode_decay (F : Wave) : Tendsto (fun k => mode k F) cofinite (𝓝 0) := by
  have h := (hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 haarAddCircle ℂ F)).summable
  simp only [fourierCoeff_toLp] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using! h.tendsto_cofinite_zero.sqrt

/-- The weight boundary system cannot also occur on constants, since
modes at powers of a prime could not decay. -/
theorem Recurs.nonresonant (hF : Recurs n a ε F) (h : mode 1 F ≠ 0)
    {p : ℕ} (hp : p.Prime) : a p ≠ (p:ℂ)^(n+1) + ε p := by
  intro he
  let q := (p:ℂ)^(n+1)
  let c (r : ℕ) := mode ((p:ℤ)^r) F
  have e (r : ℕ) : q * c (r+1) - ε p * c r = q * mode 1 F := by
    induction r with
    | zero =>
      have h0 := hF p hp 1
      have nd : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
      rw [he, ite_eq_right nd, mul_one] at h0
      simp only [c, q, pow_zero, zero_add, pow_one]
      linear_combination -h0
    | succ r ih =>
      have hr := hF p hp ((p:ℤ)^(r+1))
      rw [he, ite_eq_left (dvd_pow_self _ (Nat.succ_ne_zero _)), pow_succ' (p:ℤ),
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero),
        ← pow_succ', ← pow_succ'] at hr
      rw [← ih]
      unfold c q
      linear_combination -hr
  have tc : Tendsto c atTop (𝓝 0) :=
    ((mode_decay F).mono_left atTop_le_cofinite).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.one_lt : 1 < (p:ℤ)))
  have t := ((tc.comp (tendsto_add_atTop_nat 1)).const_mul q).sub (tc.const_mul (ε p))
  simp only [Function.comp_apply, e, mul_zero, sub_self] at t
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0)) h
    (tendsto_nhds_unique tendsto_const_nhds t)

theorem Recurs.span {H : Wave} (hF : Recurs n a ε F) (hG : Recurs n a ε G)
    (hH : Recurs n a ε H) (f1 : mode 1 F ≠ 0) (fm : mode (-1) F = 0)
    (g1 : mode 1 G = 0) (gm : mode (-1) G ≠ 0) :
    ∃ x y : ℂ, H = x • F + y • G := by
  refine ⟨mode 1 H / mode 1 F, mode (-1) H / mode (-1) G,
    hH.ext ((hF.smul _).add (hG.smul _)) ⟨2, Nat.prime_two,
      hF.nonresonant f1 Nat.prime_two⟩ ?_ ?_⟩
  · rw [map_add, map_smul, map_smul, g1, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ f1]
  · rw [map_add, map_smul, map_smul, fm, smul_zero, zero_add, smul_eq_mul, div_mul_cancel₀ _ gm]

theorem mode_star (F : Wave) (k : ℤ) :
    mode k (star F) = conj (mode (-k) F) := by
  change fourierCoeff _ _ = conj (fourierCoeff _ _)
  simp only [fourierCoeff, smul_eq_mul, neg_neg]
  rw [← integral_conj]
  congr 1
  funext x
  rw [fourier_neg, map_mul]
  rfl

open scoped MatrixGroups
open UpperHalfPlane hiding I
open Function.Periodic

/-- Cusp form coefficients input, period 1. -/
structure Series {Γ : Subgroup (GL (Fin 2) ℝ)} (n : ℕ)
    (f : CuspForm Γ ((n:ℤ)+2)) (a : ℕ → ℂ) : Prop where
  pos : 0 < n
  zero : a 0 = 0
  series (z : ℍ) : HasSum (fun k => a k * qParam 1 z ^ k) (f z)

/-- Newform coefficients input (without needing newness). -/
structure Expansion {Γ : Subgroup (GL (Fin 2) ℝ)} (n : ℕ)
    (f : CuspForm Γ ((n:ℤ)+2)) (a ε : ℕ → ℂ) : Prop extends Series n f a where
  one : a 1 = 1
  hecke (p k : ℕ) (hp : p.Prime) :
    a p * a k = a (p*k) + (p:ℂ)^(n+1) * ε p * (if p ∣ k then a (k/p) else 0)

namespace Series

open scoped Real

def constant (n : ℕ) : ℂ := -I * I^n * n.factorial / (2*π)^(n+1)

theorem constant_ne_zero : constant n ≠ 0 := by
  simp [constant, Nat.factorial_ne_zero, Real.pi_ne_zero]

def term (n : ℕ) (a : ℕ → ℂ) (t : ℝ) (k : ℕ) : ℂ :=
  (a k * exp (-(2*π*k * t))) * (t * I)^n

theorem term_integral (n : ℕ) (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k) :
    -I * (∫ t : ℝ in Set.Ioi 0, term n a t k) = constant n * (a k / k^(n+1)) := by
  have h := integral_cpow_mul_exp_neg_mul_Ioi (a := (n:ℂ)+1)
    (by simp; positivity) (r := 2*π*k) (by positivity)
  rw [Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, cpow_natCast, ofReal_mul, ofReal_ofNat,
    ofReal_natCast] at h
  rw [show (n:ℂ)+1 = ((n+1 : ℕ):ℂ) by norm_cast, cpow_natCast] at h
  have e (t : ℝ) : term n a t k = (a k * I^n) * ((t:ℂ)^n * exp (-(2*π*k*t))) := by
    rw [term, mul_pow]
    ring
  simp_rw [e, integral_const_mul, h]
  rw [constant, div_pow, mul_pow]
  ring

theorem qParam_fourier (x t : ℝ) (k : ℕ) :
    qParam 1 (x + t*I) ^ k = exp (-(2*π*k*t)) * fourier k (x : UnitAddCircle) := by
  rw [qParam, ← exp_nat_mul, fourier_coe_apply, ← exp_add]
  push_cast
  congr 1
  linear_combination (k * (2*π) * t) * I_sq

def slice (n : ℕ) (a : ℕ → ℂ) (t : ℝ) : Wave :=
  ∑' k, term n a t k • fourier k

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {f : CuspForm Γ ((n:ℤ)+2)} (E : Series n f a)
include E

theorem slice_point_series (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => term n a t k * fourier k (x : UnitAddCircle)) (kernel n f x t) := by
  have hz : 0 < (x+t*I).im := by simpa using ht
  rw [kernel, ofComplex_apply_of_im_pos hz]
  refine (HasSum.congr_fun ((E.series ⟨_,hz⟩).mul_right _) ?_)
  intro k
  rw [term, coe_mk, qParam_fourier]
  ring

theorem slice_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun k => term n a t k • fourier k) (slice n a t) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa [norm_smul, fourier_norm, fourier_eval_zero, -fourier_apply] using
    (E.slice_point_series 0 ht).summable.norm

theorem slice_apply (x : ℝ) {t : ℝ} (ht : 0 < t) :
    slice n a t (x : UnitAddCircle) = kernel n f x t :=
  (ContinuousMap.hasSum_apply (E.slice_series ht) x).unique (E.slice_point_series x ht)

theorem mode_slice (k : ℤ) {t : ℝ} (ht : 0 < t) :
    mode k (slice n a t) = term n a t k.toNat := by
  rw [← ((mode k).hasSum (E.slice_series ht)).tsum_eq]
  simp_rw [map_smul, mode_fourier, smul_eq_mul]
  rw [tsum_eq_single k.toNat]
  · split
    · rw [mul_one]
    · next h =>
      rw [show k.toNat = 0 by omega, term, E.zero]; simp
  · intro i hi
    rw [ite_eq_right (by omega), mul_zero]

variable [Γ.IsArithmetic]

theorem slice_integrable : IntegrableOn (slice n a) (Set.Ioi 0) := by
  have ae : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi 0), 0 < t :=
    ae_restrict_mem measurableSet_Ioi
  have meas : AEStronglyMeasurable (slice n a) (volume.restrict (Set.Ioi 0)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop (α := Finset ℕ))
      (f := fun s t => ∑ k ∈ s, term n a t k • fourier k) ?_
      (ae.mono fun t ht => E.slice_series ht)
    intro s
    unfold term
    exact Continuous.aestronglyMeasurable (by fun_prop)
  obtain ⟨B,iB,hB⟩ := kernel_bound f E.pos
  refine iB.mono' meas (ae.mono fun t ht => ?_)
  have h (x : ℝ) : ‖slice n a t (x : UnitAddCircle)‖ ≤ B t := by
    rw [E.slice_apply x ht]
    exact hB _ (by simp [closedH]) _ ht
  exact ((slice n a t).norm_le ((norm_nonneg _).trans (h 0))).mpr
    fun y => QuotientAddGroup.induction_on y h

omit E in
def wave (n : ℕ) (a : ℕ → ℂ) : Wave :=
  -I • ∫ t : ℝ in Set.Ioi 0, slice n a t

theorem wave_apply (x : ℝ) :
    wave n a (x : UnitAddCircle) = edge n f x := by
  rw [wave, edge, ContinuousMap.smul_apply, ContinuousMap.integral_apply E.slice_integrable,
    smul_eq_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => E.slice_apply _ ht

theorem wave_point (x : ℚ) : wave n a (point x) = edge n f x := by
  rw [point, E.wave_apply, ofReal_ratCast]

theorem mode_wave (k : ℤ) :
    mode k (wave n a) = constant n * (a k.toNat / k.toNat ^ (n+1)) := by
  rw [wave, map_smul, ← (mode k).integral_comp_comm E.slice_integrable, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => term n a t k.toNat)
    (fun t ht => E.mode_slice k ht)]
  rcases Nat.eq_zero_or_pos k.toNat with h | h
  · simp [h, term, E.zero]
  · exact term_integral n a h

theorem mode_nonpos (k : ℤ) (hk : k ≤ 0) : mode k (wave n a) = 0 := by
  rw [E.mode_wave, Int.toNat_of_nonpos hk, E.zero, zero_div, mul_zero]

end Series

open Series

namespace Expansion

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
  {f : CuspForm Γ ((n:ℤ)+2)} (E : Expansion n f a ε)
include E

theorem mode_one : mode 1 (wave n a) ≠ 0 := by
  rw [E.mode_wave]
  simpa [E.one] using (constant_ne_zero (n := n))

theorem recurs_wave : Recurs n a ε (wave n a) := by
  intro p hp k
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hp'' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases le_or_gt k 0 with hk | hk
  · rw [E.mode_nonpos k hk, E.mode_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hp'.le hk),
      E.mode_nonpos _ (show k / p ≤ 0 from (Int.ediv_le_ediv hp' hk).trans (by simp))]
    simp
  lift k to ℕ using hk.le
  have hk' : 0 < k := by exact_mod_cast hk
  have hk'' : (k:ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  rw [E.mode_wave, ← Nat.cast_mul, E.mode_wave, Int.toNat_natCast, Int.toNat_natCast]
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    mul_left_comm (a p), E.hecke p k hp]
  by_cases d : p ∣ k
  · rw [ite_eq_left d, ite_eq_left (by exact_mod_cast d), E.mode_wave, ← Int.natCast_ediv,
      Int.toNat_natCast, Nat.cast_div d hp'']
    push_cast
    rw [mul_pow, div_pow]
    field_simp
  · rw [ite_eq_right d, ite_eq_right (by exact_mod_cast d), Nat.cast_mul]
    field_simp
    ring

end Expansion

open Expansion

theorem Wave.liftOfContinuous (F : Wave) (s : ℂ → ℂ)
    (hc : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, s (F (point x)) = H x) :
    ∃ G : Wave, ∀ x : ℚ, s (F (point x)) = G (point x) := by
  obtain ⟨H, h, e⟩ := hc
  have p : Function.Periodic H 1 := by
    have : (fun y => H (y + 1)) = H := by
      refine Rat.denseRange_cast.equalizer (by fun_prop) h (funext fun x => ?_)
      change H ((x:ℝ)+1) = H x
      rw [show (x:ℝ)+1 = ((x+1:ℚ):ℝ) by simp, ← e, ← e]
      rw [point_add, show point 1 = 0 by rw [point, Rat.cast_one]; exact coe_period _, add_zero]
    exact congrFun this
  exact ⟨⟨p.lift, continuous_quot_lift _ h⟩, e⟩

/-- Assuming the continuous extension of `σ` applied to rational boundary values,
the Fourier argument finishes the positive weight case. -/
theorem transport_of_continuous {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {Λ : Subgroup SL(2, ℤ)} (hΛ : ∀ γ ∈ Λ, (γ : GL (Fin 2) ℝ) ∈ Γ)
    (σ : Gal(ℂ/ℚ)) (f g h : CuspForm Γ ((n:ℤ)+2))
    (Ef : Expansion n f a ε)
    (Eg : Expansion n g (σ ∘ a) (σ ∘ ε))
    (Eh : Expansion n h (conj ∘ σ ∘ a) (conj ∘ σ ∘ ε))
    (hc : ∃ H : ℝ → ℂ, Continuous H ∧ ∀ x : ℚ, σ (edge n f x) = H x) :
    Transport σ n Λ f g h := by
  simp_rw [← Ef.wave_point] at hc
  obtain ⟨G,hG⟩ := Wave.liftOfContinuous (wave n a) σ hc
  have rh : Recurs n (σ ∘ a) (σ ∘ ε) (star (wave n (conj ∘ σ ∘ a))) := by
    have r := Eh.recurs_wave.transport conj (star (wave n (conj ∘ σ ∘ a))) (fun _ => rfl)
    simpa only [Function.comp_def, starRingEnd_self_apply] using r
  obtain ⟨x,y,e⟩ := Eg.recurs_wave.span rh (Ef.recurs_wave.transport σ G hG)
    Eg.mode_one (Eg.mode_nonpos _ (by decide))
    (by rw [mode_star, Eh.mode_nonpos _ (by decide), map_zero])
    (by rw [mode_star, neg_neg]; exact (map_ne_zero _).mpr Eh.mode_one)
  refine transport_of_edge f Ef.pos hΛ g h σ x y (fun r => ?_)
  rw [← Ef.wave_point, ← Eg.wave_point, ← Eh.wave_point, hG, e]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler
