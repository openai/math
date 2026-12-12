import OAI.RepresentationTheory.Algebraic.Adjoint

/-!
The trace pairing identifies traceless two-by-two matrices with their dual.
-/

/-! Positive loop calculation conventions. Standard sl₂ coordinates for multiple uses (laws,
jets). -/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2

def traceless : Submodule ℂ M where
  carrier := {x | x 0 0 + x 1 1 = 0}
  add_mem' := by
    rintro x y (hx : _ = 0) (hy : _ = 0)
    show _ = 0
    rw [Matrix.add_apply, Matrix.add_apply, add_add_add_comm, hx, hy, add_zero]
  zero_mem' := add_zero _
  smul_mem' := by
    rintro c x (hx : _ = 0)
    show _ = 0
    rw [Matrix.smul_apply, Matrix.smul_apply, ← smul_add, hx, smul_zero]

abbrev TracelessMatrix := ↥traceless

def E : TracelessMatrix := ⟨!![0, 1; 0, 0], add_zero _⟩

def F : TracelessMatrix := ⟨!![0, 0; 1, 0], add_zero _⟩

def H : TracelessMatrix := ⟨!![1, 0; 0, -1], add_neg_cancel _⟩

def eStar : Dual ℂ TracelessMatrix := (Matrix.entryLinearMap ℂ _ 0 1) ∘ₗ traceless.subtype

def fStar : Dual ℂ TracelessMatrix := (Matrix.entryLinearMap ℂ _ 1 0) ∘ₗ traceless.subtype

def hStar : Dual ℂ TracelessMatrix := (Matrix.entryLinearMap ℂ _ 0 0) ∘ₗ traceless.subtype

theorem of_basis (x : TracelessMatrix) :
    (eStar x) • E + (fStar x) • F + (hStar x) • H = x := by
  apply Subtype.ext
  change x.val 0 1 • E.val + x.val 1 0 • F.val + x.val 0 0 • H.val = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H]
  exact (neg_eq_iff_add_eq_zero.mpr x.property)

theorem basis_ext {X : Type} [AddCommMonoid X] [Module ℂ X]
    {u v : TracelessMatrix →ₗ[ℂ] X} (e : u E = v E) (f : u F = v F) (h : u H = v H) :
    u = v := LinearMap.ext fun x => by
  rw [← of_basis x]
  simp only [map_add, map_smul, e, f, h]

theorem mem_traceless (x : M) : x ∈ traceless ↔ x.trace = 0 := by
  rw [Matrix.trace_fin_two]; rfl

theorem trace_zero (x : TracelessMatrix) : x.val.trace = 0 := (mem_traceless _).mp x.property

theorem trace_Ad (g : G) (x : M) : (Ad g x).trace = x.trace := by
  rw [Ad_apply, Matrix.trace_mul_cycle, g.inv_val, one_mul]

def actMatrix : RationalRep (coord True) M where
  act g := (Ad g).toLinearMap
  one := Ad_one
  mul := Ad_mul
  poly := poly_Ad

def adj : RationalRep (coord True) TracelessMatrix :=
  actMatrix.sub traceless (fun g _ h => (mem_traceless _).mpr
    ((trace_Ad g _).trans ((mem_traceless _).mp h)))

theorem adj_val (g : G) (x : TracelessMatrix) : (adj g x).val = Ad g x.val := rfl

/-- Pinch basis weights. -/
theorem diagFirst_E (z : ℂˣ) : adj (diagFirst z) E = z.val • E := by
  apply Subtype.ext
  have : E.val = matrixUnit 0 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, matrixUnit]
  simpa only [adj_val, Submodule.coe_smul_of_tower, this] using Ad_diagFirst₁ z

theorem diagFirst_F (z : ℂˣ) : adj (diagFirst z) F = (z.val)⁻¹ • F := by
  apply Subtype.ext
  have : F.val = matrixUnit 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, matrixUnit]
  simpa only [adj_val, Submodule.coe_smul_of_tower, this,
      Units.val_inv_eq_inv_val] using Ad_diagFirst₂ z

theorem diagFirst_H (z : ℂˣ) : adj (diagFirst z) H = H := by
  apply Subtype.ext
  have : H.val = matrixUnit 0 0 - matrixUnit 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, matrixUnit]
  rw [adj_val, this, map_sub, Ad_diagFirst₀, Ad_diagFirst₀]

theorem lower_E (z : ℂ) : adj (lower z) E = E - z • H - (z^2) • F := by
  apply Subtype.ext
  rw [adj_val, Ad_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lower, E, H, F, Matrix.mul_apply, pow_two]

theorem lower_H (z : ℂ) : adj (lower z) H = H + (2*z) • F := by
  apply Subtype.ext
  rw [adj_val, Ad_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lower, H, F, Matrix.mul_apply, two_mul]

def swapBasis : G where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem swapBasis_E : adj swapBasis E = F := by
  apply Subtype.ext
  rw [adj_val, Ad_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapBasis, E, F, Matrix.mul_apply]

theorem swapBasis_F : adj swapBasis F = E :=
  (congrArg (adj swapBasis) swapBasis_E).symm.trans
    (show adj swapBasis⁻¹ (adj swapBasis E) = E from RationalRep.inv_apply_apply ..)

theorem swapBasis_H : adj swapBasis H = -H := by
  apply Subtype.ext
  rw [adj_val, Ad_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapBasis, H, Matrix.mul_apply]

/-- Project onto traceless along scalars. -/
def tracelessPart : M →ₗ[ℂ] TracelessMatrix :=
  LinearMap.codRestrict traceless
    (LinearMap.id - (1/2 : ℂ) • (Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight 1)
    (fun x => (mem_traceless _).mpr (by simp; ring))

theorem tracelessPart_val (x : TracelessMatrix) : tracelessPart x.val = x := by
  apply Subtype.ext
  simp [tracelessPart, trace_zero]

private def pairMul := (LinearMap.mul ℂ M).compl₁₂ traceless.subtype traceless.subtype

def bracket : TracelessMatrix →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] TracelessMatrix :=
  (pairMul - pairMul.flip).compr₂ tracelessPart

theorem bracket_val (x y : TracelessMatrix) :
    (bracket x y).val = x.val * y.val - y.val * x.val :=
  congrArg Subtype.val (tracelessPart_val
    ⟨x.val * y.val - y.val * x.val, (mem_traceless _).mpr (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])⟩)

theorem adj_bracket (g : G) (x y : TracelessMatrix) :
    adj g (bracket x y) = bracket (adj g x) (adj g y) := by
  apply Subtype.ext
  simp only [adj_val, bracket_val, map_sub, map_mul]

theorem bracket_self (x : TracelessMatrix) : bracket x x = 0 := by
  apply Subtype.ext
  rw [bracket_val, sub_self]; rfl

theorem bracket_comm (x y : TracelessMatrix) : bracket x y = - bracket y x := by
  apply Subtype.ext
  simp [bracket_val]

theorem bracket_EF : bracket E F = H := by
  apply Subtype.ext
  rw [bracket_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, H]

theorem bracket_HE : bracket H E = (2 : ℂ) • E := by
  apply Subtype.ext
  rw [bracket_val]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [H, E, Matrix.mul_apply]

theorem bracket_FH : bracket F H = (2 : ℂ) • F := by
  simpa only [adj_bracket, swapBasis_H, swapBasis_E, map_smul, map_neg, LinearMap.neg_apply,
    bracket_comm H F, neg_neg] using congrArg (adj swapBasis) bracket_HE

theorem bracket_FE : bracket F E = -H := by rw [bracket_comm, bracket_EF]

theorem bracket_EH : bracket E H = - ((2 : ℂ) • E) := by rw [bracket_comm, bracket_HE]

theorem bracket_HF : bracket H F = - ((2 : ℂ) • F) := by rw [bracket_comm, bracket_FH]

theorem on_bracket {p : TracelessMatrix → Prop} (base : ∀ x y, p (bracket x y))
    (add : ∀ x y, p x → p y → p (x + y)) (x : TracelessMatrix) : p x := by
  rw [← of_basis x]
  have scale (a b : TracelessMatrix) (c : ℂ) : p (c • bracket a b) :=
    map_smul (bracket a) c b ▸ base a (c • b)
  have se := scale H E ((eStar x)/2)
  have sf := scale F H ((fStar x)/2)
  rw [bracket_HE, smul_smul, div_mul_cancel₀ _ (by norm_num)] at se
  rw [bracket_FH, smul_smul, div_mul_cancel₀ _ (by norm_num)] at sf
  exact add _ _ (add _ _ se sf) (by rw [← bracket_EF]; apply scale)

/-- Trace pairing. -/
def traceForm : TracelessMatrix →ₗ[ℂ] TracelessMatrix →ₗ[ℂ] ℂ :=
  pairMul.compr₂ (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

theorem traceForm_apply (x y : TracelessMatrix) : traceForm x y = (x.val * y.val).trace := rfl

theorem traceForm_comm (x y : TracelessMatrix) : traceForm x y = traceForm y x :=
  Matrix.trace_mul_comm x.val y.val

theorem traceForm_adj (g : G) (x y : TracelessMatrix) :
    traceForm (adj g x) (adj g y) = traceForm x y := by
  rw [traceForm_apply, adj_val, adj_val, ← map_mul, trace_Ad]; rfl

theorem traceForm_bracket (x y z : TracelessMatrix) :
    traceForm (bracket x y) z = traceForm x (bracket y z) := by
  rw [traceForm_apply, traceForm_apply, bracket_val, bracket_val, sub_mul, mul_sub,
      Matrix.trace_sub,
    Matrix.trace_sub, mul_assoc, Matrix.trace_mul_cycle' x.val z.val y.val, mul_assoc]

theorem traceForm_E (x : TracelessMatrix) : traceForm E x = fStar x := by
  simp [fStar, traceForm_apply, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      E]

theorem traceForm_F (x : TracelessMatrix) : traceForm F x = eStar x := by
  simp [eStar, traceForm_apply, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      F]

theorem traceForm_H (x : TracelessMatrix) : traceForm H x = 2 * hStar x := by
  simp [hStar, traceForm_apply, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      H]
  have hx : x.val 0 0 + x.val 1 1 = 0 := x.property
  linear_combination -1*hx

/-- Perfect pairing. -/
theorem traceForm_injective : Function.Injective traceForm :=
  (injective_iff_map_eq_zero traceForm).mpr fun x hx => by
    rw [← of_basis x]
    have he : eStar x = 0 := by rw [← traceForm_F, traceForm_comm, hx]; rfl
    have hf : fStar x = 0 := by rw [← traceForm_E, traceForm_comm, hx]; rfl
    have hh : 2 * hStar x = 0 := by rw [← traceForm_H, traceForm_comm, hx]; rfl
    simp [he, hf, (mul_eq_zero.mp hh).resolve_left (by norm_num)]

theorem traceForm_surjective : Function.Surjective traceForm :=
  fun ℓ => ⟨(ℓ E) • F + (ℓ F) • E + (ℓ H / 2) • H, LinearMap.ext fun x => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, traceForm_E,
      traceForm_F, traceForm_H, smul_eq_mul]
    conv_rhs => rw [← of_basis x]
    simp only [map_add, map_smul, smul_eq_mul]
    ring⟩

theorem bracket_center {x : TracelessMatrix} (hx : ∀ y, bracket x y = 0) : x = 0 := by
  apply traceForm_injective
  rw [map_zero]
  refine LinearMap.ext (fun y => ?_)
  show traceForm x y = 0
  induction y using on_bracket with
  | base a b => simp [← traceForm_bracket, hx]
  | add a b ha hb => simp [ha,hb]

end

end OAI.RepresentationTheory.CurrentAlgebra
