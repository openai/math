module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtBar
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! # Exterior differentiation on model spaces

Formulas for smooth forms presented as functions `E → Ext E`. We use the
jet formula "differentiate in a basis and wedge with the dual basis", i.e.
left multiplication.

`toAltL_d` identifies this differential degree-by-degree with Mathlib
`extDeriv`, so we inherit e.g. naturality under pullback.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Module Filter Topology
open scoped ContDiff

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
  {R : Type*} [Semiring R] [Module R M] [Module R N]
  {L : Type*} [FunLike L M N] [LinearMapClass L R M N] [LinearMap.CompatibleSMul M N ℝ R]
  {f : X → M} {x : X} {n : WithTop ℕ∞}

/-- Real continuous linear map from any linear map on a finite dimensional space;
also works e.g. on complex-linear maps. -/
def asCLM (g : L) : M →L[ℝ] N :=
  ((LinearMap.ofClass g).restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem asCLM_apply (g : L) (v : M) : asCLM g v = g v := by rfl

include R

theorem ContDiffAt.post_linear (hf : ContDiffAt ℝ n f x) (g : L) :
    ContDiffAt ℝ n (fun x => g (f x)) x :=
  (asCLM g).contDiff.contDiffAt.comp _ hf

theorem DifferentiableAt.post_linear (hf : DifferentiableAt ℝ f x) (g : L) :
    DifferentiableAt ℝ (fun x => g (f x)) x :=
  (asCLM g).differentiableAt.comp _ hf

theorem fderiv_post_linear (g : L) (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun x => g (f x)) x v = g (fderiv ℝ f x v) := by
  rw [show (fun x => g (f x)) = asCLM g ∘ f from rfl,
    ((asCLM g).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

end

open OAI.NumberTheory.Transcendence.Analytic
namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {r : WithTop ℕ∞}

-- Smooth dependence of pullback on linear map.
theorem contDiffAt_pull_const {g : X → E →L[ℝ] F} {x : X} (hg : ContDiffAt ℝ r g x)
    (a : Ext F) : ContDiffAt ℝ r (fun x => pull (g x) a) x := by
  induction a using induction with
  | algebraMap => simp; exact contDiffAt_const
  | ι ℓ =>
    simp_rw [pull_ι]
    exact (contDiffAt_const.clm_comp hg).post_linear ι
  | add a b ha hb => simp_rw [map_add]; exact ha.add hb
  | mul a b ha hb => simp_rw [map_mul]; exact ha.mul hb

theorem contDiffAt_pull {g : X → E →L[ℝ] F} {a : X → Ext F} {x : X}
    (hg : ContDiffAt ℝ r g x) (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun x => pull (g x) (a x)) x := by
  let b := finBasis ℂ (Ext F)
  conv =>
    enter [3, y]
    rw [← b.sum_repr (a y), map_sum]
  simp_rw [map_smul]
  apply _root_.ContDiffAt.sum
  exact fun i _ => (ha.post_linear (b.coord i)).smul (contDiffAt_pull_const hg _)

theorem differentiableAt_pull {g : X → E →L[ℝ] F} {a : X → Ext F} {x : X}
    (hg : DifferentiableAt ℝ g x) (ha : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (fun x => pull (g x) (a x)) x :=
  ((contDiffAt_pull (r := 1) contDiffAt_fst contDiffAt_snd).differentiableAt
    one_ne_zero).comp x (hg.prodMk ha)

theorem contDiffAt_contract {v : X → E} {a : X → Ext E} {x : X}
    (hv : ContDiffAt ℝ r v x) (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun x => contract (v x) (a x)) x := by
  let b := finBasis ℝ E
  conv =>
    enter [3, y]
    rw [← b.sum_repr (v y), map_sum]
  simp_rw [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  apply _root_.ContDiffAt.sum
  exact fun i _ => (hv.post_linear (b.coord i)).smul (ha.post_linear _)

theorem contDiffAt_eval {n : ℕ} {v : X → Fin n → E} {a : X → Ext E} {x : X}
    (hv : ∀ i, ContDiffAt ℝ r (fun y => v y i) x) (ha : ContDiffAt ℝ r a x) :
    ContDiffAt ℝ r (fun x => eval (v x) (a x)) x := by
  induction n generalizing a with
  | zero =>
    simp_rw [eval_zero]
    exact ha.post_linear aug
  | succ n ih =>
    simp_rw [eval_succ]
    exact ih (fun i => hv _) (contDiffAt_contract (hv _) ha)

/-- Continuous version of `toAlt`. -/
def toAltL (n : ℕ) : Ext E →ₗ[ℂ] (E [⋀^Fin n]→L[ℝ] ℂ) where
  toFun a :=
    { toAlternatingMap := toAlt n a
      cont := by
        change Continuous (fun v => toAlt n a v)
        simp only [toAlt_apply]
        rw [continuous_iff_continuousAt]
        intro v
        exact (contDiffAt_eval (r := 1) (v := id) (by intro i; fun_prop)
          contDiffAt_const).continuousAt }
  map_add' a b := by
    ext v
    change toAlt n (a + b) v = toAlt n a v + toAlt n b v
    simp
  map_smul' c a := by
    ext v
    change toAlt n (c • a) v = c • toAlt n a v
    simp

theorem toAltL_apply (n : ℕ) (a : Ext E) (v : Fin n → E) :
    toAltL n a v = eval v a := toAlt_apply ..

section

variable {I : Type*} [Fintype I]

private def symbol' (b : Basis I ℝ E) : (E →L[ℝ] Ext E) →ₗ[ℂ] Ext E where
  toFun L := ∑ i, ι (Cov.dual b i) * L (b i)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

private theorem eval_symbol' (b : Basis I ℝ E) (L : E →L[ℝ] Ext E)
    {n : ℕ} (v : Fin (n+1) → E) :
    eval v (symbol' b L) =
      ∑ j : Fin (n+1), (-1 : ℂ) ^ (j : ℕ) * eval (j.removeNth v) (L (v j)) := by
  simp only [symbol', LinearMap.coe_mk, AddHom.coe_mk, map_sum, eval_ι_mul, mul_assoc,
    Cov.dual_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs =>
    rw [← b.sum_repr (v j), map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, LinearMap.map_smul_of_tower, Complex.real_smul]
  rfl

/-- Symbol of exterior differentiation. -/
def symbol : (E →L[ℝ] Ext E) →ₗ[ℂ] Ext E := symbol' (finBasis ℝ E)

theorem eval_symbol (L : E →L[ℝ] Ext E) {n : ℕ} (v : Fin (n+1) → E) :
    eval v (symbol L) =
      ∑ j : Fin (n+1), (-1 : ℂ) ^ (j : ℕ) * eval (j.removeNth v) (L (v j)) :=
  eval_symbol' ..

@[simp] theorem aug_symbol (L : E →L[ℝ] Ext E) : aug (symbol L) = 0 := by
  simp [symbol, symbol']

theorem symbol_eq (b : Basis I ℝ E) (L : E →L[ℝ] Ext E) :
    symbol L = ∑ i, ι (Cov.dual b i) * L (b i) := by
  refine ext_eval ?_
  rintro (_|n) v
  · simp
  · rw [eval_symbol]
    exact (eval_symbol' b L v).symm

end

/-- Exterior derivative of a form on a vector space, using a basis
to wedge the Fréchet derivative. -/
@[expose] def d (α : E → Ext E) (x : E) : Ext E := symbol (fderiv ℝ α x)

theorem d_eq {I : Type*} [Fintype I] (b : Basis I ℝ E) (α : E → Ext E) (x : E) :
    d α x = ∑ i, ι (Cov.dual b i) * fderiv ℝ α x (b i) := symbol_eq b _

@[simp] theorem aug_d (α : E → Ext E) (x : E) : aug (d α x) = 0 := aug_symbol _

variable {α η : E → Ext E} {x : E}

theorem eval_d (h : DifferentiableAt ℝ α x) {n : ℕ} (v : Fin (n+1) → E) :
    eval v (d α x) = ∑ j : Fin (n+1), (-1 : ℂ) ^ (j : ℕ) *
      fderiv ℝ (fun y => eval (j.removeNth v) (α y)) x (v j) := by
  simp only [d, eval_symbol, fderiv_post_linear _ h]

/-- Agreement with Mathlib's exterior derivative. -/
theorem toAltL_d (h : DifferentiableAt ℝ α x) (n : ℕ) :
    toAltL (n+1) (d α x) = extDeriv (fun y => toAltL n (α y)) x := by
  ext v
  rw [toAltL_apply, eval_d h, extDeriv_apply (h.post_linear _)]
  simp [toAltL_apply, zsmul_eq_mul]

theorem d_congr (h : α =ᶠ[𝓝 x] η) : d α x = d η x := by
  simp only [d, h.fderiv_eq]

theorem contDiffAt_d_of (h : ContDiffAt ℝ (r+1) α x) : ContDiffAt ℝ r (d α) x :=
  (h.fderiv_right le_rfl).post_linear symbol

theorem contDiffAt_d (h : ContDiffAt ℝ ∞ α x) : ContDiffAt ℝ ∞ (d α) x :=
  contDiffAt_d_of (by simpa using h)

@[simp] theorem d_const (a : Ext E) (x : E) : d (fun _ => a) x = 0 := by simp [d]

theorem d_add (hα : DifferentiableAt ℝ α x) (hη : DifferentiableAt ℝ η x) :
    d (fun x => α x + η x) x = d α x + d η x := by
  simp [d, fderiv_fun_add hα hη]

theorem d_neg (α : E → Ext E) (x : E) : d (fun x => -α x) x = -d α x := by simp [d]

theorem d_sub (hα : DifferentiableAt ℝ α x) (hη : DifferentiableAt ℝ η x) :
    d (fun x => α x - η x) x = d α x - d η x := by
  simp [d, fderiv_fun_sub hα hη]

theorem d_mul (hα : DifferentiableAt ℝ α x) (hη : DifferentiableAt ℝ η x) :
    d (fun x => α x * η x) x = d α x * η x + sign (α x) * d η x := by
  let b := finBasis ℝ E
  simp only [d_eq b, fderiv_fun_mul' hα hη, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_apply, mul_add, add_comm, mul_assoc,
    ← mul_assoc (sign (α x)), ← ι_mul, mul_assoc]
  rfl

theorem d_algebraMap {f : E → ℂ} (h : DifferentiableAt ℝ f x) :
    d (fun y => algebraMap ℂ _ (f y)) x = ι (fderiv ℝ f x) := by
  let b := finBasis ℝ E
  rw [d_eq b]
  conv_rhs => rw [← Cov.sum_dual b (fderiv ℝ f x), map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Algebra.smul_def, Algebra.commutes]
  congr 1
  exact fderiv_post_linear (Algebra.linearMap ℂ (Ext E)) h _

theorem d_smul {f : E → ℂ} (hf : DifferentiableAt ℝ f x) (hα : DifferentiableAt ℝ α x) :
    d (fun y => f y • α y) x = ι (fderiv ℝ f x) * α x + f x • d α x := by
  have h : DifferentiableAt ℝ (fun y => algebraMap ℂ (Ext E) (f y)) x :=
    hf.post_linear (Algebra.linearMap ℂ (Ext E))
  simp only [Algebra.smul_def, d_mul h hα, d_algebraMap hf, AlgHom.commutes]

theorem d_const_smul (c : ℂ) (hα : DifferentiableAt ℝ α x) :
    d (fun y => c • α y) x = c • d α x := by
  simp [d_smul (differentiableAt_const _) hα]

theorem proj_d (k : ℤ) (hα : DifferentiableAt ℝ α x) :
    proj k (d α x) = d (fun y => proj (k-1) (α y)) x := by
  simp only [d_eq (finBasis ℝ E), fderiv_post_linear _ hα, map_sum, (hasDeg_ι _).proj_mul_right]

theorem hasDeg_d (k : ℤ) (hα : DifferentiableAt ℝ α x)
    (h : ∀ᶠ y in 𝓝 x, HasDeg (α y) k) : HasDeg (d α x) (k+1) := by
  rw [← proj_eq_self_iff, proj_d _ hα, add_sub_cancel_right]
  exact d_congr (h.mono fun _ hy => hy.proj_self)

theorem scale_d (c : ℂ) (hα : DifferentiableAt ℝ α x) :
    scale c (d α x) = c • d (fun y => scale c (α y)) x := by
  simp [d_eq (finBasis ℝ E), fderiv_post_linear _ hα, Finset.smul_sum]

theorem d_sign (hα : DifferentiableAt ℝ α x) :
    d (fun y => sign (α y)) x = -sign (d α x) := by
  simp [sign, scale_d _ hα]

theorem d_bar (hα : DifferentiableAt ℝ α x) :
    d (fun y => bar (α y)) x = bar (d α x) := by
  simp [d_eq (finBasis ℝ E), fderiv_post_linear _ hα]

/-- Cartan formula for a constant vector field. -/
theorem contract_d (v : E) (hα : DifferentiableAt ℝ α x) :
    contract v (d α x) = fderiv ℝ α x v - d (fun y => contract v (α y)) x := by
  let b := finBasis ℝ E
  simp only [d_eq b, map_sum, contract_ι_mul, Finset.sum_sub_distrib, fderiv_post_linear _ hα]
  congr 1
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp [Cov.dual_apply]

theorem toAltL_pull (g : E →L[ℝ] F) (n : ℕ) (a : Ext F) :
    toAltL n (pull g a) = (toAltL n a).compContinuousLinearMap g := by
  ext v
  simp [toAltL_apply, eval_pull, Function.comp_def]

/-- Pullback of a form in local coordinates. -/
@[expose] def pullback (f : E → F) (a : F → Ext F) (x : E) : Ext E :=
  pull (fderiv ℝ f x) (a (f x))

theorem contDiffAt_pullback_of {f : E → F} {a : F → Ext F} (hf : ContDiffAt ℝ (r+1) f x)
    (ha : ContDiffAt ℝ r a (f x)) : ContDiffAt ℝ r (pullback f a) x :=
  contDiffAt_pull (hf.fderiv_right le_rfl) (ha.comp x (hf.of_le le_self_add))

theorem contDiffAt_pullback {f : E → F} {a : F → Ext F} (hf : ContDiffAt ℝ ∞ f x)
    (ha : ContDiffAt ℝ ∞ a (f x)) : ContDiffAt ℝ ∞ (pullback f a) x :=
  contDiffAt_pullback_of (by simpa using hf) ha

theorem differentiableAt_pullback {f : E → F} {a : F → Ext F} (hf : ContDiffAt ℝ 2 f x)
    (ha : DifferentiableAt ℝ a (f x)) : DifferentiableAt ℝ (pullback f a) x :=
  differentiableAt_pull ((hf.fderiv_right (by exact le_rfl)).differentiableAt one_ne_zero)
    (ha.comp x (hf.differentiableAt (by simp)))

theorem pullback_comp {f : E → F} {g : F → G} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (a : G → Ext G) :
    pullback (g ∘ f) a x = pullback f (pullback g a) x := by
  simp [pullback, fderiv_comp x hg hf, pull_comp]

@[simp] theorem pullback_id (a : E → Ext E) : pullback id a = a := by
  funext x; simp [pullback]

theorem d_pullback_of {f : E → F} {a : F → Ext F} (hf : ContDiffAt ℝ 2 f x)
    (ha : DifferentiableAt ℝ a (f x)) :
    d (pullback f a) x = pullback f (d a) x := by
  apply ext_eval
  rintro (_|n) v
  · simp [pullback]
  rw [← toAltL_apply, ← toAltL_apply, toAltL_d (differentiableAt_pullback hf ha)]
  simp only [pullback, toAltL_pull, toAltL_d ha]
  rw [extDeriv_pullback (ha.post_linear (toAltL n)) hf (by simp)]

theorem d_pullback {f : E → F} {a : F → Ext F} (hf : ContDiffAt ℝ ∞ f x)
    (ha : DifferentiableAt ℝ a (f x)) :
    d (pullback f a) x = pullback f (d a) x :=
  d_pullback_of (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) ha

@[simp] theorem toAltL_zero_d (a : E → Ext E) (x : E) : toAltL 0 (d a x) = 0 := by
  ext; simp [toAltL_apply]

theorem d_d_of (h : ContDiffAt ℝ 2 α x) : d (d α) x = 0 := by
  have hd : DifferentiableAt ℝ (d α) x := (contDiffAt_d_of (r := 1) h).differentiableAt one_ne_zero
  apply ext_eval
  rintro (_|n) v
  · simp
  rw [map_zero, ← toAltL_apply, toAltL_d hd]
  cases n with
  | zero => simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ n =>
    have e : (fun y => toAltL (n+1) (d α y)) =ᶠ[𝓝 x] extDeriv (fun y => toAltL n (α y)) :=
      (h.eventually (by simp)).mono fun _ hy => toAltL_d (hy.differentiableAt (by simp)) _
    rw [e.extDeriv_eq, extDeriv_extDeriv_apply (h.post_linear _) (by simp)]
    simp

theorem d_d (h : ContDiffAt ℝ ∞ α x) : d (d α) x = 0 :=
  d_d_of (h.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)))

end Ext
end OAI.NumberTheory.Transcendence.Analytic
