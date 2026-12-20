module
public import OAI.NumberTheory.RankCircuits.LT.Arch.Matrices

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Filter Topology XL.Auto GL2
open scoped Real ComplexConjugate ComplexOrder
namespace Theta.Clarina

def size (v : ℂ × ℂ) := ‖v.1‖^2 + ‖v.2‖^2

def row (v : ℂ × ℂ) (g : GL2 ℂ) : ℂ × ℂ :=
  (v.1*g.a + v.2*g.c, v.1*g.b + v.2*g.d)

def R (g : GL2 ℂ) := ‖g.c‖^2 + ‖g.d‖^2

def Z (g : GL2 ℂ) : ℂ :=
  (g.a*conj g.c + g.b*conj g.d) / (det g : ℂ) / R g

@[fun_prop] lemma continuous_size : Continuous size := by unfold size; fun_prop

@[fun_prop] lemma continuous_R : Continuous R := by unfold R; fun_prop

@[fun_prop] lemma continuous_row {X : Type} [TopologicalSpace X]
    {v : X → ℂ × ℂ} {g : X → GL2 ℂ} (hv : Continuous v) (hg : Continuous g) :
    Continuous fun x => row (v x) (g x) := by unfold row; fun_prop

lemma cmul_conj (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

lemma R_conj (g : GL2 ℂ) : (R g : ℂ) = g.c * conj g.c + g.d * conj g.d := by
  rw [R,Complex.ofReal_add,cmul_conj,cmul_conj]

lemma size_pos {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < size v := by
  unfold size
  by_cases hz : v.1 = 0
  · have : v.2 ≠ 0 := fun h => hv (Prod.ext hz h)
    positivity
  · positivity

lemma R_pos (g : GL2 ℂ) : 0 < R g := by
  refine size_pos (v:=(g.c,g.d)) fun h => (det g).ne_zero ?_
  change (g.c, g.d) = (0,0) at h
  rw [Prod.mk.injEq] at h
  rw [val_det,h.1,h.2]
  simp

lemma R_ne (g : GL2 ℂ) : (R g : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (R_pos _).ne'

@[fun_prop] lemma continuous_Z : Continuous Z := by
  unfold Z
  exact Continuous.div
    (Continuous.div (by fun_prop) (by fun_prop) (fun g => (det g).ne_zero))
    (by fun_prop) R_ne

lemma row_mul (v : ℂ × ℂ) (g h : GL2 ℂ) :
    row v (g*h) = row (row v g) h := by
  apply Prod.ext <;> simp [row] <;> ring

lemma size_scalar (v : ℂ × ℂ) (z : ℂˣ) :
    size (row v (scalar z)) = size v * ‖(z:ℂ)‖^2 := by
  simp [row,size]; ring

lemma lagrange (v : ℂ × ℂ) (g : GL2 ℂ) :
    size v * R g = ‖v.1*g.d - v.2*g.c‖^2 + ‖v.1*conj g.c + v.2*conj g.d‖^2 := by
  rw [← Complex.ofReal_inj,Complex.ofReal_mul,R_conj]
  simp only [size,Complex.ofReal_add, ← cmul_conj,map_add,map_sub,map_mul,starRingEnd_self_apply]
  ring

lemma size_row (g : GL2 ℂ) (x s : ℂ) :
    size (row (x / (det g : ℂ), s) g) =
      ‖x‖^2 / R g + R g * ‖s + Z g * x‖^2 := by
  let v := row (x / (det g : ℂ), s) g
  have h₁ : v.1*g.d - v.2*g.c = x := by
    rw [← div_mul_cancel₀ x (det g).ne_zero]
    dsimp [v,row]
    rw [val_det]
    ring
  have h₂ : v.1*conj g.c + v.2*conj g.d = (s + Z g * x) * R g := by
    dsimp [v,row]
    rw [add_mul s, mul_right_comm (Z g), Z,div_mul_cancel₀ _ (R_ne _), R_conj]
    ring
  apply mul_right_cancel₀ (R_pos g).ne'
  rw [lagrange,h₁,h₂,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (R_pos _),
      add_mul, div_mul_cancel₀ _ (R_pos _).ne']
  ring

/-- Rotate a fixed row to the vertical. -/
lemma turn (v : ℂ × ℂ) :
    ∃ k ∈ Arch.orth ℂ, ∀ g, size (row v (k*g)) = size v * R g := by
  by_cases hz : v = 0
  · subst v
    exact ⟨_,one_mem _,by simp [size,row]⟩
  let r := (√(size v) : ℂ)
  have rn : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (size_pos hz)).ne'
  have rs : r^2 = v.1 * conj v.1 + v.2 * conj v.2 := by
    rw [cmul_conj,cmul_conj,← Complex.ofReal_add]
    unfold r
    rw [← Complex.ofReal_pow, Real.sq_sqrt (size_pos hz).le]
    rfl
  let k : GL2 ℂ := ⟨v.2/r,conj v.1/r,-v.1/r,conj v.2/r, by
    have : v.2/r*(conj v.2/r) - conj v.1/r*(-v.1/r) = 1 := by
      field_simp
      rw [rs]
      ring
    rw [this]; exact isUnit_one⟩
  refine ⟨k, ?_, fun g => ?_⟩
  · rw [Arch.orth_iff]
    have rc : conj r = r := Complex.conj_ofReal _
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [k,Matrix.mul_apply, Fin.sum_univ_two, rc] <;> field_simp
    all_goals try rw [rs]
    all_goals ring
  · have hk : row v k = (0,r) := by
      apply Prod.ext <;> dsimp [row,k] <;> field_simp
      · ring
      · rw [rs]
    have rr : ‖r‖^2 = size v := by simp [r,Real.sq_sqrt (size_pos hz).le]
    rw [row_mul,hk]
    simp [size,row,R,mul_pow,rr]
    ring

def rise (g : GL2 ℂ) : ℂˣ :=
  Units.mk0 _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (R_pos g)).ne')

@[fun_prop] lemma continuous_rise : Continuous rise := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  change Continuous (fun g => ((√(R g) : ℝ) : ℂ))
  fun_prop

lemma rise_norm (g : GL2 ℂ) : ‖(rise g : ℂ)‖^2 = R g := by
  simp [rise, Real.sq_sqrt (R_pos g).le]

lemma R_diagA (g : GL2 ℂ) (u : ℂˣ) : R (diagA u * g) = R g := by simp [R]

lemma Z_diagA (g : GL2 ℂ) (u : ℂˣ) : Z (diagA u * g) = Z g := by
  simp [Z,R_diagA]
  field_simp

lemma R_upper (g : GL2 ℂ) (t : ℂ) : R (upper t * g) = R g := by simp [R]

lemma Z_upper (g : GL2 ℂ) (t : ℂ) :
    Z (upper t * g) = t / (det g : ℂ) + Z g := by
  simp [Z,R_upper]
  have := R_ne g
  field_simp
  rw [R_conj]
  ring

end Theta.Clarina
end OAI.NumberTheory.RankCircuits.LT
