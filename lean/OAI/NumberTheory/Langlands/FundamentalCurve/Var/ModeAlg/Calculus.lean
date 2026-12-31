module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixBase
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Calculus

/-!
# Calculus over the test algebra
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

open scoped ContDiff
variable [Fintype ι] [Fintype κ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞ω}

lemma smooth_iff {X : E → M.Rect ι κ} {s : E} :
    ContDiffAt ℝ k X s ↔ ∀ i j, ContDiffAt ℝ k (fun t => X t i j) s := by
  change ContDiffAt ℝ k (fun t i j => X t i j) s ↔ _
  simp_rw [contDiffAt_pi]

omit [Fintype ι] in
lemma deriv_iff {X : ℝ → M.Rect ι κ} {D : M.Rect ι κ} {s : ℝ} :
    HasDerivAt X D s ↔ ∀ i j, HasDerivAt (fun t => X t i j) (D i j) s := by
  change HasDerivAt (fun t i j => X t i j) (fun i j => D i j) s ↔ _
  simp_rw [hasDerivAt_pi]

lemma smooth_mul [Fintype τ] {X : E → M.Rect ι κ} {Y : E → M.Rect κ τ} {s : E}
    (hx : ContDiffAt ℝ k X s) (hy : ContDiffAt ℝ k Y s) :
    ContDiffAt ℝ k (fun t => X t * Y t) s := by
  rw [M.smooth_iff] at *
  intro i j
  simp_rw [mul_apply]
  fun_prop

omit [Fintype ι] in
lemma deriv_mul [Fintype τ] {X : ℝ → M.Rect ι κ} {Y : ℝ → M.Rect κ τ}
    {D D' s} (hx : HasDerivAt X D s) (hy : HasDerivAt Y D' s) :
    HasDerivAt (fun t => X t * Y t) (D * Y s + X s * D') s := by
  rw [M.deriv_iff] at *
  intro i j
  simp_rw [Matrix.add_apply, mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun r _ => (hx i r).mul (hy r j))

lemma Mat.smooth_star {x : E → M.Mat} {s}
    (hx : ContDiffAt ℝ k x s) :
    ContDiffAt ℝ k (fun t => star (x t)) s := by
  let f : M.Mat →L[ℝ] M.Mat :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun _ _ => by simp
      cont := continuous_star }
  exact f.contDiff.contDiffAt.comp s hx

lemma smooth_adj {X : E → M.Rect ι κ} {s}
    (hx : ContDiffAt ℝ k X s) :
    ContDiffAt ℝ k (fun t => (X t)ᴴ) s := by
  rw [M.smooth_iff] at *
  exact fun i j => Mat.smooth_star M (hx j i)

lemma deriv_adj {X : ℝ → M.Rect ι κ} {D s}
    (hx : HasDerivAt X D s) :
    HasDerivAt (fun t => (X t)ᴴ) Dᴴ s := by
  rw [M.deriv_iff] at *
  exact fun i j => (hx j i).star

lemma smooth_theta {x : E → M.Mat} {s} (hx : ContDiffAt ℝ k x s) :
    ContDiffAt ℝ k (fun t => M.theta (x t)) s :=
  M.theta.toContinuousLinearMap.contDiff.contDiffAt.comp s hx

lemma smooth_tr {X : E → M.Sq ι} {s} (hx : ContDiffAt ℝ k X s) :
    ContDiffAt ℝ k (fun t => M.tr (X t)) s :=
  (M.tr (ι := ι)).toContinuousLinearMap.contDiff.contDiffAt.comp s hx

lemma smooth_eval {X Y : E → M.Sq ι} {s}
    (hx : ContDiffAt ℝ k X s) (hy : ContDiffAt ℝ k Y s) :
    ContDiffAt ℝ k (fun t => M.eval (X t) (Y t)) s := by
  simp_rw [M.eval_apply]
  exact M.smooth_tr (M.smooth_mul hx hy)

lemma smooth_square {x : E → M.Probe ι} {s}
    (hx : ContDiffAt ℝ k x s) :
    ContDiffAt ℝ k (fun t => M.square (x t)) s := by
  rw [contDiffAt_pi] at hx
  exact M.smooth_iff.mpr (fun i j => (hx i).mul (Mat.smooth_star M (hx j)))

lemma smooth_attach {A : E → M.Sq ι} {B : E → M.Rect ι κ} {C : E → M.Sq κ} {s}
    (ha : ContDiffAt ℝ k A s) (hb : ContDiffAt ℝ k B s) (hc : ContDiffAt ℝ k C s) :
    ContDiffAt ℝ k (fun t => M.attach (A t) (B t) (C t)) s := by
  rw [M.smooth_iff] at *
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact Mat.smooth_star M (hb j i)
  · exact hc i j

lemma deriv_attach {A : ℝ → M.Sq ι} {B : ℝ → M.Rect ι κ} {C : ℝ → M.Sq κ}
    {A' B' C' s}
    (ha : HasDerivAt A A' s) (hb : HasDerivAt B B' s) (hc : HasDerivAt C C' s) :
    HasDerivAt (fun t => M.attach (A t) (B t) (C t)) (M.attach A' B' C') s := by
  rw [M.deriv_iff] at *
  rintro (i|i) (j|j)
  · exact ha i j
  · exact hb i j
  · exact (hb j i).star
  · exact hc i j

/-! For use with `fun_prop`: mark local rules as needed, e.g.
`attribute [local fun_prop] ModeAlg.smooth_mul ModeAlg.smooth_adj`. -/

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-! ## Calculus of determinant, inverse and installation -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

open scoped MatrixVolume.BlockNorm ContDiff
variable [Fintype ι] {X : ℝ → M.Sq ι} {D : M.Sq ι} {s : ℝ} {k : ℕ∞ω}

private lemma tr_strip (D : M.Sq ι) :
    MatrixVolume.tr (M.strip D) = M.tr D := by
  rw [MatrixVolume.tr,M.tr_apply,trace,trace]
  change MatrixVolume.theta (∑ i, (D i i).val) = _
  rw [← Mat.val_sum]; rfl

private lemma smooth_strip : ContDiff ℝ k (M.strip (ι := ι) (κ := ι)) :=
  (M.stripLinear (ι := ι) (κ := ι)).toContinuousLinearMap.contDiff

private lemma deriv_strip (hx : HasDerivAt X D s) :
    HasDerivAt (fun t => M.strip (X t)) (M.strip D) s :=
  (M.stripLinear (ι := ι) (κ := ι)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hx

private lemma left_inv :
    ∃ f : MatrixVolume.Sq M.n ι →L[ℝ] M.Sq ι, ∀ D, f (M.strip D) = D := by
  obtain ⟨f,h⟩ := (M.stripLinear (ι := ι) (κ := ι)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.strip_injective)
  exact ⟨f.toContinuousLinearMap, fun D => DFunLike.congr_fun h D⟩

variable {M}

lemma PD.contDiffAt_det (h : M.PD D) : ContDiffAt ℝ k M.det D := by
  have e : (M.det (ι := ι)) = MatrixVolume.factor M.a ∘ M.strip :=
    funext (fun _ => M.factor_strip.symm)
  rw [e]
  exact (MatrixVolume.contDiffAt_factor ((M.pos_strip D).mpr h) M.a).comp D
    M.smooth_strip.contDiffAt

lemma PD.hasDerivAt_det (h : M.PD (X s)) (hx : HasDerivAt X D s) :
    HasDerivAt (fun t => M.det (X t))
      (M.a * M.eval D (M.inv (X s)) * M.det (X s)) s := by
  have z := MatrixVolume.hasDerivAt_factor ((M.pos_strip (X s)).mpr h)
    (M.deriv_strip hx) M.a
  simp only [← M.strip_inv, ← M.strip_mul, M.tr_strip, M.factor_strip] at z
  exact z

open scoped ComplexOrder

lemma PD.contDiffAt_inv (h : M.PD D) : ContDiffAt ℝ k M.inv D := by
  classical
  obtain ⟨f,hf⟩ := M.left_inv (ι := ι)
  have e : (M.inv (ι := ι)) = f ∘ MatrixVolume.inverse ∘ M.strip :=
    funext (fun X => by simp only [Function.comp_apply, ← M.strip_inv, hf])
  rw [e]
  exact f.contDiff.contDiffAt.comp D
    ((MatrixVolume.contDiffAt_inverse (D := M.strip D) h.flat.isUnit).comp D
      M.smooth_strip.contDiffAt)

lemma PD.hasDerivAt_inv (h : M.PD (X s)) (hx : HasDerivAt X D s) :
    HasDerivAt (fun t => M.inv (X t)) (-(M.inv (X s) * D * M.inv (X s))) s := by
  classical
  obtain ⟨f,hf⟩ := M.left_inv (ι := ι)
  have z := MatrixVolume.hasDerivAt_inverse (h' := M.deriv_strip hx) h.flat.isUnit
  have z' := f.hasFDerivAt.comp_hasDerivAt s z
  simpa only [Function.comp_def, ← M.strip_inv, ← M.strip_mul, ← M.strip_neg, hf] using z'

variable (M)
variable [Fintype κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → M.Sq ι} {g : E → M.Rect ι κ} {x : E}

lemma smooth_det (hf : ContDiffAt ℝ k f x) (hx : M.PD (f x)) :
    ContDiffAt ℝ k (fun t => M.det (f t)) x :=
  hx.contDiffAt_det.comp x hf

lemma smooth_inv (hf : ContDiffAt ℝ k f x) (hx : M.PD (f x)) :
    ContDiffAt ℝ k (fun t => M.inv (f t)) x :=
  hx.contDiffAt_inv.comp x hf

lemma smooth_resp (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun t => M.resp (f t) (g t)) x :=
  contDiffAt_const.sub (M.smooth_mul (M.smooth_mul (M.smooth_adj hg) hf) hg)

lemma smooth_install (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (hx : M.PD (M.resp (f x) (g x))) :
    ContDiffAt ℝ k (fun t => M.install (f t) (g t)) x :=
  hf.add (M.smooth_mul (M.smooth_mul (M.smooth_mul hf hg)
    (M.smooth_inv (M.smooth_resp hf hg) hx))
      (M.smooth_adj (M.smooth_mul hf hg)))

lemma smooth_undo (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (hx : M.PD (f x)) :
    ContDiffAt ℝ k (fun t => M.undo (f t) (g t)) x :=
  M.smooth_inv ((M.smooth_inv hf hx).add (M.smooth_mul hg (M.smooth_adj hg)))
    (hx.inv.add (M.psd_gram _))

lemma smooth_fullCov (hg : ContDiffAt ℝ k g x) (hx : M.BasePD (g x)) :
    ContDiffAt ℝ k (fun t => M.fullCov (g t)) x :=
  M.smooth_inv (contDiffAt_const.sub (M.smooth_mul hg (M.smooth_adj hg)))
    (M.basePD_iff.mp hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
