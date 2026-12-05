module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

namespace OAI

/-! Self-dual component value space. -/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Monopole

open scoped RealInnerProductSpace

/-- The self-dual (or anti-self-dual) components in the coordinates
01+23, 02−13, 03+12 (or 01−23, 02+13, 03−12). -/
def DualityComponents (E : Type*) := PiLp 2 (fun _ : Fin 3 => E)

namespace DualityComponents

variable {E F : Type*}

def coord (x : DualityComponents E) : Fin 3 → E := WithLp.ofLp x
instance : CoeFun (DualityComponents E) (fun _ => Fin 3 → E) := ⟨coord⟩

@[ext] theorem ext {x y : DualityComponents E} (h : ∀ i, x i = y i) : x = y :=
  WithLp.ofLp_injective _ (funext h)

/-- Constructor. -/
def ofFun (x : Fin 3 → E) : DualityComponents E := WithLp.toLp 2 x

@[simp] theorem ofFun_apply (x : Fin 3 → E) (i : Fin 3) : ofFun x i = x i := rfl

@[simp] theorem ofFun_coord (x : DualityComponents E) : ofFun x = x := rfl

/-- Constructor. -/
def mk (x0 x1 x2 : E) : DualityComponents E := ofFun ![x0,x1,x2]

@[simp] theorem mk_apply (x0 x1 x2 : E) (i : Fin 3) :
    mk x0 x1 x2 i = ![x0,x1,x2] i := rfl

@[simp] theorem mk_coord (x : DualityComponents E) : mk (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

local notation "U" => PiLp 2 (fun _ : Fin 3 => E)
instance [MeasurableSpace E] : MeasurableSpace (DualityComponents E) :=
    inferInstanceAs (MeasurableSpace U)

variable [NormedAddCommGroup E]
instance : NormedAddCommGroup (DualityComponents E) := inferInstanceAs (NormedAddCommGroup U)
instance [NormedSpace ℝ E] : NormedSpace ℝ (DualityComponents E) := inferInstanceAs (NormedSpace ℝ U)
instance [NormedSpace ℝ E] [FiniteDimensional ℝ E] : FiniteDimensional ℝ (DualityComponents E) :=
  inferInstanceAs (FiniteDimensional ℝ U)
instance [InnerProductSpace ℝ E] : InnerProductSpace ℝ (DualityComponents E) :=
  inferInstanceAs (InnerProductSpace ℝ U)
instance [Nontrivial E] : Nontrivial (DualityComponents E) := inferInstanceAs (Nontrivial U)
instance [CompleteSpace E] : CompleteSpace (DualityComponents E) := inferInstanceAs (CompleteSpace U)
instance [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] : BorelSpace
    (DualityComponents E) :=
  inferInstanceAs (BorelSpace U)

theorem norm_sq_eq_sum (x : DualityComponents E) : ‖x‖^2 = ∑ i, ‖x i‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ x

theorem norm_apply_le (x : DualityComponents E) (i : Fin 3) : ‖x i‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

theorem inner_eq_sum [InnerProductSpace ℝ E] (x y : DualityComponents E) : ⟪x, y⟫ = ∑ i, ⟪x i, y i⟫ :=
  PiLp.inner_apply x y

@[simp] theorem zero_apply (i : Fin 3) : (0 : DualityComponents E) i = 0 := rfl
@[simp] theorem add_apply (x y : DualityComponents E) (i : Fin 3) : (x + y) i = x i + y i := rfl
@[simp] theorem neg_apply (x : DualityComponents E) (i : Fin 3) : (-x) i = -x i := rfl
@[simp] theorem sub_apply (x y : DualityComponents E) (i : Fin 3) : (x - y) i = x i - y i := rfl

variable [NormedSpace ℝ E]

@[simp] theorem smul_apply (r : ℝ) (x : DualityComponents E) (i : Fin 3) : (r • x) i = r • x i := rfl

/-- Coordinate projection. -/
def proj (i : Fin 3) : DualityComponents E →L[ℝ] E := PiLp.proj _ _ i
@[simp] theorem proj_apply (i : Fin 3) (x : DualityComponents E) : proj i x = x i := rfl

omit [NormedSpace ℝ E] in
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → DualityComponents E) (i : Fin 3) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, (f j) i := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s h ih => simp [Finset.sum_insert h, ih]

/-- Coordinate equivalence. -/
def equiv : DualityComponents E ≃L[ℝ] (Fin 3 → E) := PiLp.continuousLinearEquiv _ _ _

@[simp] theorem equiv_apply (x : DualityComponents E) : equiv x = x := rfl
@[simp] theorem equiv_symm_apply (x : Fin 3 → E) : equiv.symm x = ofFun x := rfl

@[simp] theorem finrank [FiniteDimensional ℝ E] :
    Module.finrank ℝ (DualityComponents E) = 3 * Module.finrank ℝ E := by
  rw [(equiv (E:=E)).toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]; simp

/-- Coordinate inclusion. -/
def single (i : Fin 3) : E →L[ℝ] DualityComponents E :=
  (equiv (E:=E)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun _ => E) i)

@[simp] theorem single_apply (i : Fin 3) (x : E) (j : Fin 3) :
    single i x j = if j = i then x else 0 :=
  Pi.single_apply i x j

@[simp] theorem sum_single (x : DualityComponents E) : ∑ i, single i (x i) = x := by
  ext; simp

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Constructor for self-dual components of a family of maps. -/
def piL : (Fin 3 → E →L[ℝ] F) →L[ℝ] E →L[ℝ] DualityComponents F :=
  (ContinuousLinearMap.compL ℝ E _ _ (equiv (E:=F)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.piEquivL ℝ E (fun _ : Fin 3 => F)).toContinuousLinearMap

@[simp] theorem piL_apply (f : Fin 3 → E →L[ℝ] F) (x : E) (i : Fin 3) :
    piL f x i = f i x := rfl

/-- Coordinatewise application. -/
def mapL : (E →L[ℝ] F) →L[ℝ] DualityComponents E →L[ℝ] DualityComponents F :=
  piL.comp (ContinuousLinearMap.pi (fun i =>
    (ContinuousLinearMap.compL ℝ _ E F).flip (proj i)))

@[simp] theorem mapL_apply (T : E →L[ℝ] F) (x : DualityComponents E) (i : Fin 3) :
    mapL T x i = T (x i) := rfl

end DualityComponents
end Yamabe.Monopole

end

end OAI
