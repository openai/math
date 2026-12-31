module

public import OAI.NumberTheory.Langlands.RatPSD.Core
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Hilbert space of a PSD form with a (potential) complex structure

When the rational space has a quarter-turn, if the form is invariant
the real Hilbert space has a compatible complex structure. We construct
the real structure so that it definitionally agrees with restricting
scalars on the complex structure when available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A quarter-turn on a rational vector space. -/
class Quarter (E : Type*) [AddCommGroup E] [Module ℚ E] where
  turn : E →ₗ[ℚ] E
  turn_turn (x : E) : turn (turn x) = -x

namespace RatPSD

open Quarter
open scoped InnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℚ E] [Quarter E] (q : RatPSD E)
  {F : Type*} [AddCommGroup F] [Module ℚ F] [Quarter F]

/-- The quarter-turn preserves the PSD form. -/
class TurnInvariant : Prop where
  eval_turn' (x : E) : q (turn x) = q x

lemma eval_turn [q.TurnInvariant] (x : E) : q (turn x) = q x := TurnInvariant.eval_turn' _

lemma turnInvariant_comp [q.TurnInvariant] (f : F →ₗ[ℚ] E)
    (hf : ∀ x, f (turn x) = turn (f x)) : (q.comp f).TurnInvariant :=
  ⟨fun x => by simp only [comp_apply, hf, q.eval_turn]⟩

instance : (0 : RatPSD E).TurnInvariant := ⟨fun _ => rfl⟩

/-- Extension of the quarter-turn when possible. -/
def preTurn : q.model.space →L[ℝ] q.model.space :=
  open Classical in
  if h : ∃ f : q.model.space →L[ℝ] q.model.space,
      ∀ x, f (q.model.j x) = q.model.j (turn x) then h.choose else 0

section Turn

variable [q.TurnInvariant]

private lemma preTurn_j (x : E) : q.preTurn (q.model.j x) = q.model.j (turn x) := by
  unfold preTurn
  split
  next h => exact h.choose_spec _
  next h =>
    let := NormedSpace.restrictScalars ℚ ℝ q.model.space
    let f : E →ₗ[ℚ] q.model.space :=
      { q.model.j with map_smul' := map_rat_smul q.model.j }
    let g := (f.comp turn).extendOfNorm f
    exfalso
    refine h ⟨{ g with map_smul' := map_real_smul g g.continuous }, ?_⟩
    change ∀ x, g (f x) = f (turn x)
    refine LinearMap.extendOfNorm_eq (f := f.comp turn) q.model.dense ⟨1, fun x => ?_⟩
    rw [one_mul, ← sq_le_sq₀ (by positivity) (by positivity)]
    change ‖q.model.j (turn x)‖ ^ 2 ≤ ‖q.model.j x‖ ^ 2
    simp only [← real_inner_self_eq_norm_sq, q.model.inner_eq, bil_diag, q.eval_turn, le_refl]

private lemma preTurn_twice (x : q.model.space) : q.preTurn (q.preTurn x) = -x := by
  induction x using q.model.dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y => rw [preTurn_j, preTurn_j, turn_turn, map_neg]

private lemma preTurn_pair (x y : q.model.space) :
    ⟪q.preTurn x, q.preTurn y⟫_ℝ = ⟪x, y⟫_ℝ := by
  refine q.model.dense.induction_on₂ (p := fun x y => ⟪q.preTurn x, q.preTurn y⟫_ℝ = ⟪x, y⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v => ?_) x y
  rw [preTurn_j, preTurn_j, q.model.inner_eq, q.model.inner_eq]
  have := q.eval_turn (u + v)
  rw [map_add, q.add, q.add, q.eval_turn, q.eval_turn] at this
  linarith

private lemma preTurn_skew (x y : q.model.space) :
    ⟪q.preTurn x, y⟫_ℝ = -⟪x, q.preTurn y⟫_ℝ := by
  rw [← preTurn_pair, preTurn_twice, inner_neg_left]

end Turn

/-- Potential complex multiplication. -/
def preSMul (z : ℂ) (x : q.model.space) : q.model.space :=
  z.re • x + z.im • q.preTurn x

private lemma preSMul_real (r : ℝ) (x : q.model.space) :
    q.preSMul r x = r • x := by simp [preSMul]

/-- Hilbert completion. We use a dedicated type to arrange definitional
compatibility of scalar structures. -/
structure H (q : RatPSD E) [Quarter E] where
  val : q.model.space

def box : q.H ≃ q.model.space :=
  ⟨H.val, fun x => ⟨x⟩, fun _ => rfl, fun _ => rfl⟩

instance : NormedAddCommGroup q.H := q.box.normedAddCommGroup

def isometryBox : q.H ≃ᵢ q.model.space :=
  ⟨q.box, fun _ _ => rfl⟩

instance : CompleteSpace q.H :=
  q.isometryBox.completeSpace

lemma extH {x y : q.H} (h : x.val = y.val) : x = y :=
  q.box.injective h

lemma val_add (x y : q.H) : (x+y).val = x.val+y.val := rfl
lemma val_zero : (0 : q.H).val = 0 := rfl

instance : SMul ℝ q.H := ⟨fun r x => ⟨q.preSMul r x.val⟩⟩

lemma val_real_smul (r : ℝ) (x : q.H) : (r • x).val = r • x.val :=
  preSMul_real _ _ _

instance : NormedSpace ℝ q.H where
  mul_smul r s x := extH _ (by simp [val_real_smul, mul_smul])
  one_smul x := extH _ (by simp [val_real_smul])
  smul_zero r := extH _ (by simp [val_real_smul, val_zero])
  smul_add r x y := extH _ (by simp [val_real_smul, val_add, smul_add])
  add_smul r s x := extH _ (by simp [val_real_smul, val_add, add_smul])
  zero_smul x := extH _ (by simp [val_real_smul, val_zero])
  norm_smul_le r x := by
    change ‖(r • x).val‖ ≤ ‖r‖ * ‖x.val‖
    rw [val_real_smul, norm_smul]

instance : InnerProductSpace ℝ q.H where
  inner x y := ⟪x.val, y.val⟫_ℝ
  norm_sq_eq_re_inner x := (real_inner_self_eq_norm_sq x.val).symm
  conj_inner_symm x y := real_inner_comm x.val y.val
  add_left x y z := inner_add_left x.val y.val z.val
  smul_left x y r := by
    change ⟪(r • x).val, y.val⟫_ℝ = _
    rw [val_real_smul, real_inner_smul_left]
    rfl

instance : NormedSpace ℚ q.H := NormedSpace.restrictScalars ℚ ℝ _

/-- The dense linear map from the original space. -/
def of : E →ₗ[ℚ] q.H :=
  let f : E →+ q.H :=
    { toFun := fun x => ⟨q.model.j x⟩
      map_zero' := extH _ q.model.j.map_zero
      map_add' := fun x y => extH _ (q.model.j.map_add x y) }
  { f with map_smul' := map_rat_smul f }

lemma denseRange_of : DenseRange q.of :=
  q.isometryBox.symm.surjective.denseRange.comp q.model.dense q.isometryBox.symm.continuous

@[simp] lemma inner_of (x y : E) : ⟪q.of x, q.of y⟫_ℝ = q.bil x y := q.model.inner_eq _ _

lemma norm_of_sq (x : E) : ‖q.of x‖ ^ 2 = q x :=
  (real_inner_self_eq_norm_sq _).symm.trans (q.inner_of x x)

@[simp] lemma norm_of (x : E) : ‖q.of x‖ = q.norm x := by
  unfold norm
  rw [← norm_of_sq, Real.sqrt_sq (_root_.norm_nonneg _)]


section Complex

instance [q.TurnInvariant] : SMul ℂ q.H := ⟨fun z x => ⟨q.preSMul z x.val⟩⟩

variable [q.TurnInvariant]

lemma val_complex_smul (z : ℂ) (x : q.H) :
    (z • x).val = z.re • x.val + z.im • q.preTurn x.val := rfl

lemma complex_norm_smul (z : ℂ) (x : q.H) : ‖z • x‖ = ‖z‖ * ‖x‖ := by
  have t : ⟪q.preTurn x.val, x.val⟫_ℝ = 0 := by
    have := preTurn_skew q x.val x.val
    rw [real_inner_comm] at this
    rw [real_inner_comm]
    linarith
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  change ‖(z • x).val‖ ^ 2 = (_ * ‖x.val‖) ^ 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x.val,
    val_complex_smul, Complex.sq_norm]
  simp only [Complex.normSq_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, preTurn_pair, t, real_inner_comm (q.preTurn _) x.val]
  ring

instance : NormedSpace ℂ q.H where
  mul_smul z w x := by
    apply extH
    simp only [val_complex_smul, Complex.mul_re, Complex.mul_im, map_add, map_smul,
      preTurn_twice]
    module
  one_smul x := by apply extH; simp [val_complex_smul]
  smul_zero z := by apply extH; simp [val_complex_smul, val_zero]
  smul_add z x y := by
    apply extH
    simp only [val_complex_smul, val_add, map_add]
    module
  add_smul z w x := by
    apply extH
    simp only [val_complex_smul, val_add, Complex.add_re, Complex.add_im]
    module
  zero_smul x := by apply extH; simp [val_complex_smul, val_zero]
  norm_smul_le z x := (complex_norm_smul q _ _).le

instance : InnerProductSpace ℂ q.H where
  inner x y := ⟨⟪x.val, y.val⟫_ℝ, ⟪q.preTurn x.val, y.val⟫_ℝ⟩
  norm_sq_eq_re_inner x := (real_inner_self_eq_norm_sq x.val).symm
  conj_inner_symm x y := by
    apply Complex.ext
    · exact real_inner_comm x.val y.val
    · change -⟪q.preTurn y.val, x.val⟫_ℝ = _
      rw [preTurn_skew, neg_neg, real_inner_comm]
  add_left x y z := by
    apply Complex.ext
    · exact inner_add_left x.val y.val z.val
    · change ⟪q.preTurn (x+y).val, z.val⟫_ℝ = _
      rw [val_add, map_add, inner_add_left]; rfl
  smul_left x y r := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, val_complex_smul, preTurn_twice,
        inner_add_left, real_inner_smul_left]

@[simp] lemma of_turn (x : E) : q.of (turn x) = Complex.I • q.of x := by
  apply extH
  rw [val_complex_smul, Complex.I_re, Complex.I_im, zero_smul, zero_add, one_smul]
  exact (q.preTurn_j x).symm

lemma re_inner (x y : q.H) : (⟪x,y⟫_ℂ).re = ⟪x,y⟫_ℝ := rfl

end Complex

end RatPSD

end OAI.NumberTheory.Langlands
