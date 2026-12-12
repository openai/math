module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredFrameFamily
public import OAI.Analysis.MatrixDerivatives
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# Griffiths transversality in a moving frame

The matrix derivative shifts filtration degree by at most one. This condition
is stable under analytic substitution and tensor products and bounds the
derivative of a row satisfying a degree constraint.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredFrameFamily

open Schanuel.Specialization Filter Matrix MatrixAnalytic OAI.Analysis
open scoped Topology Kronecker Matrix.Norms.Elementwise

variable {X Y : Type} {m n : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def tens (A : FilteredFrameFamily X n) (B : FilteredFrameFamily X m) : FilteredFrameFamily X (n × m) where
  degree i := A.degree i.1 + B.degree i.2
  basis x := Groups.glTens (A.basis x, B.basis x)

variable [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}

/-- Analytic, horizontal in a neighborhood. -/
structure Transverse (A : FilteredFrameFamily X n) (x : X) : Prop where
  analytic : AnalyticAt ℂ A.mat x
  shift : ∀ᶠ y in 𝓝 x, ∀ v,
    ShiftGE (fun i => -(A.degree i : ℤ)) (fun i => -(A.degree i : ℤ)) (-1)
      (A.coor y * fderiv ℂ A.mat y v)

namespace Transverse

variable {A : FilteredFrameFamily X n}

lemma comp [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f : Y → X} {y : Y} (h : A.Transverse (f y)) (hf : AnalyticAt ℂ f y) :
    (A.comp f).Transverse y := by
  refine ⟨h.analytic.comp hf, ?_⟩
  filter_upwards [hf.continuousAt.eventually h.analytic.eventually_analyticAt,
    hf.continuousAt.eventually h.shift, hf.eventually_analyticAt] with z hz hs hzf v
  rw [show (A.comp f).mat = A.mat ∘ f from rfl]
  erw [fderiv_comp _ hz.differentiableAt hzf.differentiableAt]
  exact hs _

lemma curve [CompleteSpace X] {f : ℂ → X} (h : A.Transverse (f 0)) (hf : AnalyticAt ℂ f 0) :
    (A.curve f).Transverse := by
  have p := h.comp hf
  constructor
  · exact analyticAt_op_iff.mpr (analyticAt_matrix_iff.mp p.analytic)
  filter_upwards [p.shift] with z hz
  exact hz 1

lemma tens {B : FilteredFrameFamily X m} (a : A.Transverse x) (b : B.Transverse x) :
    (A.tens B).Transverse x := by
  refine ⟨a.analytic.matrix_kronecker b.analytic, ?_⟩
  filter_upwards [a.shift, b.shift,
    a.analytic.eventually_analyticAt, b.analytic.eventually_analyticAt] with y ha hb h g v
  have co : (A.tens B).coor y = A.coor y ⊗ₖ B.coor y := by
    change ((Groups.glTens _)⁻¹).val = _
    rw [← map_inv]
    rfl
  rw [co, show (A.tens B).mat = (fun y => A.mat y ⊗ₖ B.mat y) from rfl]
  erw [fderiv_fun_kronecker_apply h.differentiableAt g.differentiableAt]
  rw [Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    show B.coor y * B.mat y = 1 from (B.frame y).coor_mul_mat,
    show A.coor y * A.mat y = 1 from (A.frame y).coor_mul_mat]
  rintro ⟨i,j⟩ ⟨k,l⟩ ht
  change -((A.degree i + B.degree j : ℕ) : ℤ) -
    (-((A.degree k + B.degree l : ℕ) : ℤ)) < -1 at ht
  rw [Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
  dsimp only
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add 0)
  · by_cases hj : j = l
    · subst l
      exact mul_eq_zero_of_left (@ha v i k (by dsimp only; omega)) _
    rw [one_apply_ne hj, mul_zero]
  · by_cases hi : i = k
    · subst k
      exact mul_eq_zero_of_right _ (@hb v j l (by dsimp only; omega))
    rw [one_apply_ne hi, zero_mul]

omit [DecidableEq n] [Fintype n] in
lemma zero_component {s : X → n → ℂ} (h : DifferentiableAt ℂ s x) (i : n)
    (z : (fun y => s y i) =ᶠ[𝓝 x] 0) (v) :
    fderiv ℂ s x v i = 0 := by
  change ((ContinuousLinearMap.proj i).comp (fderiv ℂ s x)) v = 0
  rw [← fderiv_apply h, z.fderiv_eq]
  simp

lemma of_horizontal (a : AnalyticAt ℂ A.mat x)
    (F : X → ℤ → Submodule ℂ (n → ℂ))
    (real : ∀ᶠ y in 𝓝 x, FrameRealizesFiltration (A.frame y) (F y))
    (hor : ∀ᶠ y in 𝓝 x, MumfordTate.H.VHS.Horizontal F y) :
    A.Transverse x := by
  refine ⟨a, ?_⟩
  filter_upwards [a.eventually_analyticAt, eventually_eventually_nhds.mpr real, hor]
    with y ay ry hy v i j hij
  dsimp only at hij
  let p : ℤ := -(A.degree j : ℤ)
  have hi : -(A.degree i : ℤ) < p - 1 := by dsimp [p]; omega
  have cm z : A.coor z * A.mat z = 1 := (A.frame z).coor_mul_mat
  obtain ⟨s,hs,sy,d⟩ := hy.lift p (A.mat y *ᵥ Pi.single j 1) (by
    refine (ry.self_of_nhds ..).mpr fun k hk => ?_
    change (A.coor y *ᵥ _) k = 0
    rw [mulVec_mulVec, cm, one_mulVec, Pi.single_eq_of_ne]
    rintro rfl; exact lt_irrefl _ hk)
  let t (z) := A.coor z *ᵥ s z
  have co : AnalyticAt ℂ A.coor y :=
    (ay.matrix_inv (A.basis y).isUnit).congr
      (Eventually.of_forall fun z => (GeneralLinearGroup.coe_inv _).symm)
  have dt : DifferentiableAt ℂ t y := (co.matrix_mulVec hs.hol).differentiableAt
  have ty : t y = Pi.single j 1 := by
    dsimp [t]; rw [sy, mulVec_mulVec, cm, one_mulVec]
  have eq : s = fun z => A.mat z *ᵥ t z := by
    funext z
    dsimp [t]
    rw [mulVec_mulVec, show A.mat z * A.coor z = 1 from (A.frame z).mat_mul_coor, one_mulVec]
  have zero := zero_component dt i (by
    filter_upwards [ry, hs.mem] with z rz sz
    exact (rz _ _).mp sz i (show -(A.degree i : ℤ) < p by omega)) v
  have e : (A.coor y *ᵥ fderiv ℂ s y v) i = 0 :=
    (ry.self_of_nhds ..).mp (d v) i hi
  rw [eq, fderiv_fun_mulVec_apply ay.differentiableAt dt, ty, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, cm, one_mulVec, Pi.add_apply, zero, add_zero] at e
  simpa using e

omit [DecidableEq n] [DecidableEq m] in
lemma vecMul_deriv {s : X → n → ℂ} {M : X → Matrix n m ℂ}
    (h : DifferentiableAt ℂ s x) (a : DifferentiableAt ℂ M x) (v) :
    fderiv ℂ (fun y => s y ᵥ* M y) x v =
      fderiv ℂ s x v ᵥ* M x + s x ᵥ* fderiv ℂ M x v :=
  fderiv_fun_bilinear_apply (vecMulBilin ℂ ℂ) h a v

lemma row (a : A.Transverse x) {s : X → n → ℂ}
    (h : AnalyticAt ℂ s x) {p : ℕ}
    (mem : ∀ᶠ y in 𝓝 x, ∀ i, A.degree i < p → (s y ᵥ* A.mat y) i = 0) :
    ∀ᶠ y in 𝓝 x, ∀ v i, A.degree i < p - 1 → (fderiv ℂ s y v ᵥ* A.mat y) i = 0 := by
  filter_upwards [a.shift, a.analytic.eventually_analyticAt, h.eventually_analyticAt,
    eventually_eventually_nhds.mpr mem] with y shift ay sy hy v i hi
  have diff : DifferentiableAt ℂ (fun y => s y ᵥ* A.mat y) y :=
    differentiableAt_bilinear (vecMulBilin ℂ ℂ) sy.differentiableAt ay.differentiableAt
  have zero := zero_component diff i (hy.mono fun _ h => h i (by omega)) v
  rw [vecMul_deriv sy.differentiableAt ay.differentiableAt, Pi.add_apply] at zero
  suffices e : (s y ᵥ* fderiv ℂ A.mat y v) i = 0 by rwa [e, add_zero] at zero
  rw [← vecMul_one (s y), ← show A.mat y * A.coor y = 1 from (A.frame y).mat_mul_coor,
    vecMul_vecMul, Matrix.mul_assoc, ← vecMul_vecMul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : A.degree j < p
  · exact mul_eq_zero_of_left (hy.self_of_nhds j hj) _
  exact mul_eq_zero_of_right _ (@shift v j i (by dsimp only; omega))

end Transverse

end OAI.NumberTheory.Transcendence.IteratedPeriods.FilteredFrameFamily
