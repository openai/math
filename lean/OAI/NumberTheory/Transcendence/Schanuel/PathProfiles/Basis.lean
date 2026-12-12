module

public import Mathlib.Analysis.CStarAlgebra.Matrix

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Connection

/-!
# Moving path basis

Conjugate lower-triangular frames by weight scalings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Matrix Filter Function Topology

namespace Holonomy.Site

variable {p : Pole} {ι : Type} [DecidableEq ι]
variable (t : Holonomy.Site p ι) (i : Coord ι) (d : Dot p) (g : Loop p)

/-- Replace one endpoint. -/
def slot : Holonomy.Site p ι := Function.update t i d

@[simp] lemma slot_self : t.slot i (t i) = t := update_eq_self ..
@[simp] lemma slot_eq : t.slot i d i = d := update_self ..
lemma slot_ne {j} (ne : j ≠ i) : t.slot i d j = t j := update_of_ne ne ..

@[fun_prop] lemma continuous_slot : Continuous (fun x : Holonomy.Site p ι × Dot p =>
    x.1.slot i x.2) := by unfold slot; fun_prop

lemma slot_twist :
    t.slot i (d.twist g) = (t.slot i d).twist (Pi.mulSingle i g) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [twist]
  · simp only [twist, slot_ne _ _ _ hj, Pi.mulSingle_eq_of_ne hj, Dot.twist_one]

lemma slot_z : (t.slot i d).z = update t.z i d.z := by
  funext j
  by_cases hj : j = i <;> simp [z, slot, hj]

end Holonomy.Site

namespace PathProfiles

open Holonomy

variable {α : Type} [Fintype α] [DecidableEq α]
variable (d : α → ℕ)

/-- Dilation by T^degree. -/
def dil (T : ℂ) : GL α ℂ :=
  if h : T ≠ 0 then gradeUnit (fun i => d i) (Units.mk0 T h) else 1

lemma dil_val {T : ℂ} (ne : T ≠ 0) :
    (dil d T).val = diagonal (fun i => T ^ d i) := by
  simp [dil, ne, gradeUnit_val]

lemma dil_inv_val {T : ℂ} (ne : T ≠ 0) :
    (dil d T)⁻¹.val = diagonal (fun i => (T ^ d i)⁻¹) := by
  simp [dil, ne, ← map_inv, gradeUnit_val]

lemma dil_mul {T U : ℂ} (ne : T ≠ 0) (ne' : U ≠ 0) :
    dil d (T*U) = dil d T * dil d U := by
  apply Units.ext
  rw [dil_val d (mul_ne_zero ne ne'), Units.val_mul, dil_val d ne, dil_val d ne',
    diagonal_mul_diagonal]
  simp [mul_pow]

/-- Move basis, scaling higher degrees more. -/
def move (T : ℂ) (M : GL α ℂ) : GL α ℂ :=
  (dil d T)⁻¹ * M * dil d T

lemma move_mul (T : ℂ) (M N : GL α ℂ) : move d T (M*N) = move d T M * move d T N := by
  unfold move; group

lemma move_inv (T : ℂ) (M : GL α ℂ) : move d T M⁻¹ = (move d T M)⁻¹ := by
  unfold move; group

lemma move_again {S T : ℂ} (ns : S ≠ 0) (nt : T ≠ 0) (M) :
    move d T (move d S M) = move d (S*T) M := by
  unfold move; rw [dil_mul d ns nt]; group

lemma move_apply {T : ℂ} (ne : T ≠ 0) (M : GL α ℂ) (i j) :
    (move d T M).val i j = (T ^ d i)⁻¹ * M.val i j * T ^ d j := by
  simp only [move, Units.val_mul, dil_inv_val d ne, dil_val d ne, mul_diagonal, diagonal_mul]

lemma takes_move {T x : ℂ} (ne : T ≠ 0) {M : GL α ℂ} (h : GradedScaling d x M.val) :
    GradedScaling d x (move d T M).val := by
  intro i j le
  rw [move_apply d ne, h i j le]
  split_ifs with hij
  · subst j; field_simp
  · simp

/-! ## Differential -/

lemma homog_one {T : ℂ} (ne : T ≠ 0) (A : Matrix α α ℂ)
    (h : ShiftHomog (fun i => d i) (fun i => d i) 1 A) :
    (dil d T)⁻¹.val * A = (T⁻¹ • A) * (dil d T)⁻¹.val := by
  ext i j
  rw [dil_inv_val d ne, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases e : d i = d j + 1
  · rw [e, pow_succ]
    field_simp
  · rw [h (by dsimp; omega)]
    simp

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]

def moving (n : ℕ) (T : ℝ) (t : Holonomy.Site p ι) : GL (Ix n ι) ℂ :=
  move deg T (cmp n t)

lemma takes_moving (n) {T : ℝ} (ne : T ≠ 0) (t : Holonomy.Site p ι) :
    GradedScaling deg tatePeriod (moving n T t).val :=
  takes_move _ (by exact_mod_cast ne) (gradedScaling_cmp _ _)

open scoped Matrix.Norms.L2Operator

lemma moving_deriv {n} {t : ℂ → Holonomy.Site p ι} {w : ℂ}
    {z dz : Coord ι → ℂ}
    (deriv : HasDerivAt (fun s => (cmp n (t s)).val)
      (omega p n z dz * (cmp n (t w)).val) w)
    {T : ℝ} (ne : T ≠ 0) :
    HasDerivAt (fun s => (moving n T (t s)).val)
      (((T:ℂ)⁻¹ • omega p n z dz) * (moving n T (t w)).val) w := by
  simp only [moving, move, Units.val_mul]
  rw [← mul_assoc, ← mul_assoc, ← homog_one _ (by exact_mod_cast ne) _ (homog_omega p n z dz),
     mul_assoc _ (omega _ _ _ _) _]
  exact (deriv.const_mul _).mul_const _

end PathProfiles
end OAI.NumberTheory.Transcendence.Schanuel
