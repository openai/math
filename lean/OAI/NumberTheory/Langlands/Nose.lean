module

public import OAI.NumberTheory.Langlands.SU2.NoseDefs
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.LinearCharacter
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.SU2.Classification

/-!
# Kernel and Weil trace as linear evaluations

Also evaluate the kernel trace of a tensor with a long irreducible
string, in terms of full traces.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate
namespace SU2

open Langlands

lemma tip_pos (t j) : 0 < tip t j := Real.exp_pos _

lemma row_pos (t j) : 0 < row t j :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

lemma ratio_pos (t j) : 0 < ratio t j := div_pos (tip_pos ..) (row_pos ..)

@[simp] lemma ratio_zero_time (j) : ratio 0 j = 1 / (j+1 : ℝ) := by simp [ratio, tip, row]

private noncomputable def χ (j : ℕ) (x : SU2) := ((sym j).char x).re

lemma char_sym_real (j : ℕ) (x : SU2) :
    (((sym j).char x).re : ℂ) = (sym j).char x := by
  suffices conj ((sym j).char x) = (sym j).char x from
    Complex.conj_eq_iff_re.mp this
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => rw [char_sym_one]; simp [map_ofNat]
  | more j h ih =>
    apply add_right_cancel (b := (sym j).char x)
    conv_lhs => rhs; rw [← h]
    rw [← map_add, ← char_sym_step, map_mul, ih]
    simp [map_ofNat]

private lemma χ_eq (j x) : (χ j x : ℂ) = (sym j).char x := char_sym_real j x

private lemma eval_χ (f : ℕ → ℝ) (j : ℕ) : evaluate f (χ j) = f j := by
  suffices LinearIndependent ℝ χ from Classical.epsilon_spec (this.exists_through f) j
  let L : (SU2 → ℝ) →ₗ[ℝ] (SU2 → ℂ) :=
    LinearMap.pi fun x => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj x)
  apply LinearIndependent.of_comp L
  have e : L ∘ χ = fun j => (Param.sym j).char := funext fun j => funext (χ_eq j)
  rw [e]
  exact (Param.linearIndependent_char _ Param.simple_sym Param.sym_injective).restrict_scalars' ℝ

private lemma mul_χ (z : ℂ) (j : ℕ) (x : SU2) :
    (z * (sym j).char x).re = z.re * χ j x := by
  rw [← χ_eq]; simp

private lemma cg {i j : ℕ} (h : i ≤ j) :
    χ i * χ j = ∑ k ∈ Finset.range (i + 1), χ (i+j-2*k) := by
  funext x
  apply Complex.ofReal_injective
  simp only [Finset.sum_apply, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_sum, χ_eq,
    ← Param.char_sym]
  rw [← Pi.mul_apply, ← Param.char_mul, Param.sym_mul_sym, min_eq_left h,
    Param.char_sum, Finset.sum_apply]

private lemma nose_mul (t : ℝ) {i j : ℕ} (h : i ≤ j) :
    nose t (χ i * χ j) = tip t j * row t i := by
  rw [cg h, nose, map_sum, row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [eval_χ, tip, tip, ← Real.exp_add, Nat.cast_sub (by omega)]
  push_cast
  congr 1
  ring

end SU2

namespace Param
open HasTime SU2
variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]

lemma kerPart_sp_char (A : Param W) (j : ℕ) (w : W) :
    (A.sp j).kerPart.char w = tip (time w) j * A.char w := by
  rw [kerPart_sp, char_twist, tip]
  push_cast
  rfl

lemma weilPart_sp_char (A : Param W) (j : ℕ) (w : W) :
    (A.sp j).weilPart.char w = row (time w) j * A.char w := by
  rw [weilPart_sp', char_sum, Finset.sum_apply, row, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [char_twist]
  push_cast
  rfl

private lemma eval_part (f : ℝ → ℕ → ℝ)
    (F : Param (W × SU2) → Param W)
    (hf0 : F 0 = 0) (hfa : ∀ P Q, F (P+Q) = F P + F Q)
    (hf : ∀ (A : Param W) j w, (F (A.sp j)).char w = f (time w) j * A.char w)
    (P : Param (W × SU2)) (w : W) (z : ℂ) :
    evaluate (f (time w)) (fun x => (z * P.char (w, x)).re) =
      (z * (F P).char w).re := by
  induction P using sp_induction with
  | zero => simp [hf0]; exact (evaluate (f (time w))).map_zero
  | sp A i _ =>
    have e : (fun x => (z * (A.sp i).char (w, x)).re) = (z * A.char w).re • χ i := by
      funext x; rw [char_sp, ← mul_assoc, mul_χ]; rfl
    rw [e, map_smul, eval_χ, hf, mul_left_comm, Complex.re_ofReal_mul,
      smul_eq_mul, mul_comm]
  | add P Q h h' =>
    rw [hfa, char_add (F P), Pi.add_apply, mul_add, Complex.add_re, ← h, ← h', ← map_add]
    congr 1; funext x; rw [char_add, Pi.add_apply, mul_add, Complex.add_re]; rfl

lemma nose_char (P : Param (W × SU2)) (w : W) (z : ℂ) :
    nose (time w) (fun x => (z * P.char (w, x)).re) =
      (z * P.kerPart.char w).re :=
  eval_part tip kerPart kerPart_zero kerPart_add kerPart_sp_char P w z

lemma body_char (P : Param (W × SU2)) (w : W) (z : ℂ) :
    body (time w) (fun x => (z * P.char (w, x)).re) =
      (z * P.weilPart.char w).re :=
  eval_part row weilPart weilPart_zero weilPart_add weilPart_sp_char P w z

/-- Highest-weight evaluation on a tensor with a long string. -/
lemma nose_tensor {P : Param (W × SU2)} (A : Param W) {j : ℕ} (h : P.dim ≤ j+1)
    (w : W) (z : ℂ) :
    nose (time w) (fun x => (z * P.char (w, x) * conj ((A.sp j).char (w, x))).re) =
      ratio (time w) j * (z * P.weilPart.char w * conj ((A.sp j).weilPart.char w)).re := by
  induction P using sp_induction with
  | zero =>
    simp; exact (nose _).map_zero
  | add P Q ih ih' =>
    rw [dim_add] at h
    rw [weilPart_add, char_add P.weilPart, Pi.add_apply, mul_add, add_mul, Complex.add_re,
      mul_add, ← ih (by omega), ← ih' (by omega), ← map_add]
    congr 1; funext x
    rw [char_add, Pi.add_apply, mul_add, add_mul, Complex.add_re]; rfl
  | sp B i hs =>
    have hij : i ≤ j := by
      rw [dim_sp] at h
      have := Nat.mul_le_mul_right (i+1) (show 1 ≤ B.dim from hs.dim_pos)
      omega
    let u := z * B.char w * conj (A.char w)
    have aux (a b : ℝ) :
        (z * (a * B.char w) * conj (b * A.char w)).re = u.re * (a*b) := by
      rw [map_mul, Complex.conj_ofReal]
      rw [show z * (a * B.char w) * (b * conj (A.char w)) = ((a*b : ℝ) : ℂ) * u by
        dsimp only [u]; push_cast; ring, Complex.re_ofReal_mul, mul_comm]
    have e : (fun x => (z * (B.sp i).char (w, x) * conj ((A.sp j).char (w, x))).re) =
        u.re • (χ i * χ j) := by
      funext x
      rw [char_sp, char_sp]
      dsimp only
      rw [mul_comm (B.char w), mul_comm (A.char w), ← χ_eq, ← χ_eq, aux]
      rfl
    rw [e, map_smul, nose_mul _ hij, smul_eq_mul, weilPart_sp_char, weilPart_sp_char, aux, ratio]
    have := row_pos (time w) j
    field_simp

end Param
end OAI.NumberTheory.Langlands
