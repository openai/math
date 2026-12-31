module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Test
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Passage
import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Debit

/-!
# Capacity

The abstract test estimate for arbitrary legs. No requirement
that candidate weights or frequencies be algebraic.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

variable {n : ℕ} {I : Type} [Fintype I]
variable {s : Probe I n} {a : Blend (Fin n)} {W : Slab n}

open Finset Real

private theorem target_sum (hit : s.Target a W) :
    a.R * (s.C + gram W) * a.R = 1 + 1 := by
  rw [Matrix.mul_add, Matrix.add_mul, gram]
  have eq : a.R * (W * Wᴴ) * a.R = gram (a.R * W) := by
    rw [gram,conjTranspose_mul,a.R_herm]
    simp only [Matrix.mul_assoc]
  rw [eq, show gram (a.R*W) = 1 + 1 - (a.R*s.C*a.R) from hit]
  abel

private theorem cancel (hit : s.Target a W) {j k} (ne : j ≠ k) :
    -gram W j k = s.C j k := by
  have eq := congrArg (fun M : Slab n => M j k) (target_sum hit)
  simp only [Blend.R, mul_diagonal,diagonal_mul,Matrix.add_apply,
    Matrix.one_apply_ne ne,add_zero] at eq
  have := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (a.root_ne k))).resolve_left
    (a.root_ne j)
  exact (eq_neg_of_add_eq_zero_left this).symm


private theorem diagonal_entry (hit : s.Target a W) (j) :
    gram W j j = ((2 / a.w j - 1 : ℝ) : ℂ) := by
  have eq := congrArg (fun M : Slab n => M j j) (target_sum hit)
  simp only [a.sandwich,Matrix.add_apply,s.diag,Matrix.one_apply_eq] at eq
  have ne : (a.w j : ℂ) ≠ 0 := by exact_mod_cast (a.pos j).ne'
  push_cast
  rw [eq_sub_iff_add_eq,eq_div_iff ne]
  linear_combination eq

private theorem normalizer (hit : s.Target a W) (j) :
    factor W j = a.w j / 2 := by
  rw [factor,diagonal_entry hit,Complex.ofReal_re,
    show 1 + (2/a.w j-1) = 2/a.w j by ring,inv_div]

private theorem miss_diag (p : Panel n) (j) (x : ℝ) : p.miss j j x = (1-x)^2 := by
  rw [Panel.miss, p.diag₁,p.diag₂,one_mul,Complex.conj_ofReal,Complex.ofReal_re,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

private theorem term (hit : s.Target a W) (p : Panel n) (j k) :
    factor W j * factor W k * p.miss j k (-gram W j k) =
      (if j=k then 1 else 0) + a.w j * a.w k * p.miss j k (s.C j k) / 4 := by
  rw [normalizer hit,normalizer hit]
  split
  · subst k
    rw [diagonal_entry hit,← Complex.ofReal_neg,s.diag,← Complex.ofReal_one,
      miss_diag,miss_diag]
    have := a.pos j
    field_simp
    ring
  · rename_i ne
    rw [cancel hit ne]
    ring


private theorem cost_at (hit : s.Target a W) (p : Panel n) :
    loadSq p W = n + discrepancySq s p a / 4 := by
  unfold loadSq discrepancySq
  simp only [term hit,sum_add_distrib,sum_div]
  simp

private theorem budget_at (hit : s.Target a W) (p : Panel n) (P : Slab n) :
    2 * allowance p W P = p.M + p.slack a + tr (a.R * W * P * (a.R * W)ᴴ) := by
  have id : a.R * W * P * (a.R * W)ᴴ = a.R * (W * P * Wᴴ) * a.R := by
    rw [conjTranspose_mul,a.R_herm]
    simp only [Matrix.mul_assoc]
  rw [id,allowance,Panel.slack,tr,trace,Complex.re_sum]
  conv_rhs =>
    rw [show p.M = ∑ j, a.w j * p.M by rw [← sum_mul,a.sum,one_mul]]
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Matrix.diag_apply,a.sandwich,normalizer hit,Complex.re_ofReal_mul]
  ring

/-- General capacity bound. -/
theorem capacity (sel : s.Selected a) {p} (tested : Tested s p) :
    0 ≤ discrepancySq s p a ∧
    s.b.w s.target ≤ p.M + p.slack a + discrepancy s p a * √(p.R + s.t) := by
  obtain ⟨W,low,unit,hit⟩ := target_exists s a
  obtain ⟨P,v,size,comparison⟩ := passage tested low unit
  rw [cost_at hit] at size comparison
  have nn : 0 ≤ discrepancySq s p a := by linarith
  refine ⟨nn,?_⟩

  have four : √(4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]
  rw [add_sub_cancel_left, Real.sqrt_div nn, four] at comparison
  rw [discrepancy]
  linarith [budget_at hit p P, Debit.bound sel hit v]

theorem exact_upper (sel : s.Selected a) {m} (good : Accurate s a m) :
    s.b.w s.target ≤ m := by
  obtain ⟨R,good⟩ := good
  apply le_of_forall_pos_le_add
  intro ε pos
  let c := √(R + s.t)
  have one : 0 < 1+c := add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)
  have small := div_pos pos one
  obtain ⟨p,tested,mass,bound,err,slack⟩ := good _ small
  have le : √(p.R + s.t) ≤ c := sqrt_le_sqrt (by linarith)
  calc
    _ ≤ p.M + p.slack a + discrepancy s p a * √(p.R + s.t) := (capacity sel tested).2
    _ ≤ m + ε/(1+c) + (ε/(1+c)) * c :=
      add_le_add (add_le_add mass.le slack) (mul_le_mul err le (sqrt_nonneg _) small.le)
    _ = _ := by field_simp; ring


end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
