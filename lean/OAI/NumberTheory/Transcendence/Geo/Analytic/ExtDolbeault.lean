module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtType
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtD

/-! # Dolbeault differentials in coordinates

We define the two pieces of d via the Wirtinger projections
on derivatives. The formulas show that they are intrinsic:
they are precisely the pieces raising or preserving holomorphic
degree, and can be recovered from d and twisting.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff
open Module Wirtinger
open Complex (I)
open scoped QuickTower

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  {L : Type*} [FunLike L F G] [LinearMapClass L ℂ F G] {f : E → F} {x : E}

theorem plus_fderiv_post_linear (g : L) (hf : DifferentiableAt ℝ f x) (v : E) :
    plus (fderiv ℝ (fun x => g (f x)) x) v = g (plus (fderiv ℝ f x) v) := by
  simp [plus_apply, fderiv_post_linear _ hf]

theorem minus_fderiv_post_linear (g : L) (hf : DifferentiableAt ℝ f x) (v : E) :
    minus (fderiv ℝ (fun x => g (f x)) x) v = g (minus (fderiv ℝ f x) v) := by
  simp [minus_apply, fderiv_post_linear _ hf]

end

open OAI.NumberTheory.Transcendence.Analytic
namespace Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J]

/-- Holomorphic part of exterior differentiation. -/
def del (α : E → Ext E) (x : E) : Ext E := symbol (plus (fderiv ℝ α x))

/-- Antiholomorphic part of exterior differentiation. -/
def dbar (α : E → Ext E) (x : E) : Ext E := symbol (minus (fderiv ℝ α x))

theorem del_symbol (α : E → Ext E) (x : E) :
    del α x = symbol (plus (fderiv ℝ α x)) := by rfl

theorem dbar_symbol (α : E → Ext E) (x : E) :
    dbar α x = symbol (minus (fderiv ℝ α x)) := by rfl

theorem del_add_dbar (α : E → Ext E) (x : E) :
    del α x + dbar α x = d α x := by
  rw [del, dbar, ← map_add, plus_add_minus]; rfl

theorem symbol_plus (b : Basis J ℂ E) (T : E →L[ℝ] Ext E) :
    symbol (plus T) = ∑ i, ι (Cov.dz b i) * plus T (b i) := by
  rw [symbol_eq (realBasis b), sum_pair_bool]
  simp [Cov.dz_as_dual, add_mul]

theorem symbol_minus (b : Basis J ℂ E) (T : E →L[ℝ] Ext E) :
    symbol (minus T) = ∑ i, ι (Cov.bar (Cov.dz b i)) * minus T (b i) := by
  rw [symbol_eq (realBasis b), sum_pair_bool]
  simp [Cov.bar_dz_as_dual, sub_eq_add_neg, add_mul]

theorem del_eq (b : Basis J ℂ E) (α : E → Ext E) (x : E) :
    del α x = ∑ i, ι (Cov.dz b i) * plus (fderiv ℝ α x) (b i) :=
  symbol_plus ..

theorem dbar_eq (b : Basis J ℂ E) (α : E → Ext E) (x : E) :
    dbar α x = ∑ i, ι (Cov.bar (Cov.dz b i)) * minus (fderiv ℝ α x) (b i) :=
  symbol_minus ..

variable {α η : E → Ext E} {x : E}

theorem del_congr (h : α =ᶠ[𝓝 x] η) : del α x = del η x := by
  simp only [del, h.fderiv_eq]

@[simp] theorem del_const (a : Ext E) (x : E) : del (fun _ => a) x = 0 := by simp [del]

theorem twist_del (a b : ℂ) (h : DifferentiableAt ℝ α x) :
    twist a b (del α x) = a • del (fun y => twist a b (α y)) x := by
  simp [del_eq (complexFinBasis E), plus_fderiv_post_linear _ h, Finset.smul_sum,
    twist_ι_plus (Cov.isPlus_dz _ _)]

theorem hproj_del (p : ℤ) (h : DifferentiableAt ℝ α x) :
    hproj p (del α x) = del (fun y => hproj (p-1) (α y)) x := by
  simp [del_eq (complexFinBasis E), plus_fderiv_post_linear _ h, (hasType_dz _ _).hdeg.hproj_mul_right]

theorem dbar_congr (h : α =ᶠ[𝓝 x] η) : dbar α x = dbar η x := by
  simp only [dbar, h.fderiv_eq]

@[simp] theorem dbar_const (a : Ext E) (x : E) : dbar (fun _ => a) x = 0 := by simp [dbar]

theorem twist_dbar (a b : ℂ) (h : DifferentiableAt ℝ α x) :
    twist a b (dbar α x) = b • dbar (fun y => twist a b (α y)) x := by
  simp [dbar_eq (complexFinBasis E), minus_fderiv_post_linear _ h, Finset.smul_sum,
    twist_ι_minus (Cov.isMinus_bar_dz _ _)]

theorem hproj_dbar (p : ℤ) (h : DifferentiableAt ℝ α x) :
    hproj p (dbar α x) = dbar (fun y => hproj p (α y)) x := by
  simp [dbar_eq (complexFinBasis E), minus_fderiv_post_linear _ h, (hasType_bar_dz _ _).hdeg.hproj_mul_right]

theorem proj_del (n : ℤ) (h : DifferentiableAt ℝ α x) :
    proj n (del α x) = del (fun y => proj (n-1) (α y)) x := by
  simp [del_eq (complexFinBasis E), plus_fderiv_post_linear _ h, (hasDeg_ι _).proj_mul_right]

theorem del_algebraMap {f : E → ℂ} (h : DifferentiableAt ℝ f x) :
    del (fun y => algebraMap ℂ _ (f y)) x = ι (plus (fderiv ℝ f x)) := by
  let b := complexFinBasis E
  rw [del_eq b]
  conv_rhs => rw [← Cov.sum_dz_plus b, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Algebra.smul_def, Algebra.commutes]
  congr 1
  exact plus_fderiv_post_linear (Algebra.linearMap ℂ (Ext E)) h _

theorem proj_dbar (n : ℤ) (h : DifferentiableAt ℝ α x) :
    proj n (dbar α x) = dbar (fun y => proj (n-1) (α y)) x := by
  simp [dbar_eq (complexFinBasis E), minus_fderiv_post_linear _ h, (hasDeg_ι _).proj_mul_right]

theorem dbar_algebraMap {f : E → ℂ} (h : DifferentiableAt ℝ f x) :
    dbar (fun y => algebraMap ℂ _ (f y)) x = ι (minus (fderiv ℝ f x)) := by
  let b := complexFinBasis E
  rw [dbar_eq b]
  conv_rhs => rw [← Cov.sum_dz_minus b, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Algebra.smul_def, Algebra.commutes]
  congr 1
  exact minus_fderiv_post_linear (Algebra.linearMap ℂ (Ext E)) h _

theorem twist_d_twist (h : DifferentiableAt ℝ α x) :
    twist (-1) 1 (d (fun y => twist (-1) 1 (α y)) x) = -del α x + dbar α x := by
  rw [← del_add_dbar, map_add, twist_del _ _ (h.post_linear _), twist_dbar _ _ (h.post_linear _)]
  simp

theorem dbar_eq_zero (h : DifferentiableAt ℂ α x) : dbar α x = 0 := by
  rw [dbar, (isPlus_fderiv h).minus_eq, map_zero]

theorem del_eq_d (h : DifferentiableAt ℂ α x) : del α x = d α x := by
  rw [← del_add_dbar, dbar_eq_zero h, add_zero]

end Ext
end OAI.NumberTheory.Transcendence.Analytic
