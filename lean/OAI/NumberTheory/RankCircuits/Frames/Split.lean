module

public import OAI.NumberTheory.RankCircuits.Frames.Packing
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# A balanced-rank splitting lemma (toward quasi-polynomial frames)

Choose an integral basis nearly minimizing the determinant of the leading principal block
(Gram determinant of the first sublattice basis). Write the form in upper block coordinates
`(p,q,C)`. A rank-one exchange manipulation bounds
`minSq p⁻¹ * minSq q` away from zero. Via Minkowski, passing to either subproblem `p` or `q`
degrades a minimum bound (primal or dual) by at most a polynomial factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]


private theorem rank_det (p s : SPD n) (v t : n → ℝ) (k : ℝ)
    (h : ∀ x, s.eval x = p.eval (x + (v ⬝ᵥ x) • t) + (v ⬝ᵥ x)^2 * k) :
    s.mat.det = p.mat.det * ((1 + v ⬝ᵥ t)^2 + p⁻¹.eval v * k) := by
  let a := p.mat *ᵥ t
  let b := p.mat⁻¹ *ᵥ v
  let c := a + (p.eval t + k) • v
  let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![t i, b i]
  let Y : Matrix (Fin 2) n ℝ := Matrix.of ![v,c]
  have h0 (i) : (p.mat * X) i 0 = a i := rfl
  have h1 (i) : (p.mat * X) i 1 = v i := by
    change (p.mat *ᵥ p.mat⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, mat_mul_inv, one_mulVec]
  have e : s.mat = p.mat * (1 + X * Y) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [entry_eq_eval, h, h, h, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
    change _ = p.mat i j + (a i * v j + v i * c j)
    simp [eval_add, eval_smul, c, a, dotProduct_add, add_dotProduct, mulVec_smul]
    ring
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  rw [det_fin_two]
  simp only [Matrix.add_apply]
  change (1 + v ⬝ᵥ t)*(1 + c ⬝ᵥ b) - (0 + v ⬝ᵥ b)*(0 + c ⬝ᵥ t)
    = (1 + v ⬝ᵥ t)^2 + (v ⬝ᵥ b)*k
  have ab : a ⬝ᵥ b = v ⬝ᵥ t := by
    unfold a b
    rw [dotProduct_comm, dot_swap p, mulVec_mulVec, mat_mul_inv, one_mulVec, dotProduct_comm]
  have at' : a ⬝ᵥ t = p.eval t := dotProduct_comm ..
  simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul, ab, at']
  ring

omit [DecidableEq n] in
private theorem rank_mulVec {m : Type*} (u : m → ℝ) (v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm ..

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem exchange_det (p : SPD n) (q : SPD m) (C U : Matrix n m ℝ)
    (v : n → ℝ) (y : m → ℝ) :
    ((p.upper q C).pull (upperGL U * lowerGL (vecMulVec y v))).first.mat.det =
      p.mat.det * ((1 + v ⬝ᵥ ((C+U) *ᵥ y))^2 + p⁻¹.eval v * q.eval y) := by
  apply rank_det
  intro x
  rw [eval_first, ← pull_pull, pull_upper_upper, eval_pull]
  simp [val_lowerGL, fromBlocks_mulVec, Function.comp_def, rank_mulVec, eval_upper,
    show (fun _ : m => (0:ℝ)) = 0 from rfl, mulVec_smul, eval_smul]

def SmallFirst (E : SPD (n ⊕ m)) : Prop :=
  ∀ g : GL (n ⊕ m) ℤ, E.first.mat.det ≤ 2 * (E.pull (zg g)).first.mat.det

variable [Nonempty n]

theorem exists_smallFirst (E : SPD (n ⊕ m)) :
    ∃ g : GL (n ⊕ m) ℤ, SmallFirst (E.pull (zg g)) := by
  let f := fun g : GL (n ⊕ m) ℤ => (E.pull (zg g)).first.mat.det
  let b := (minSq E / Fintype.card n) ^ Fintype.card n
  have cp : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (minSq_pos E) cp
  have bound (g) : b ≤ f g := by
    apply le_trans _ (minkowski _)
    refine pow_le_pow_left₀ pos.le (div_le_div_of_nonneg_right ?_ cp.le) _
    exact le_trans (minSq_pull_zg E g).symm.le (minSq_le_first _)
  have infpos : 0 < ⨅ g, f g := (pow_pos pos _).trans_le (le_ciInf bound)
  obtain ⟨g,h⟩ := exists_lt_of_ciInf_lt (show (⨅ g, f g) < 2 * ⨅ g, f g by linarith)
  refine ⟨g, fun k => h.le.trans ?_⟩
  rw [pull_pull, ← map_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ciInf_le (f := f) ⟨b, Set.forall_mem_range.mpr bound⟩ _

variable [Nonempty m]

theorem exchange (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) : 1 ≤ 4 * (minSq p⁻¹ * minSq q) := by
  obtain ⟨v,⟨u,hu⟩,hv⟩ := exists_prim_min p⁻¹
  obtain ⟨y,⟨w,hw⟩,hy⟩ := exists_prim_min q
  let x := 1 + zv v ⬝ᵥ (C *ᵥ zv y)
  let U := vecMulVec ((-round x) • u) w
  have k := h (upperGL U * lowerGL (vecMulVec y v))
  rw [first_upper, map_mul, zg_upperGL, zg_lowerGL, zm_vecMulVec y v,
    exchange_det, hv, hy] at k
  have e : 1 + zv v ⬝ᵥ ((C + zm U) *ᵥ zv y) = x - round x := by
    unfold U
    rw [add_mulVec, dotProduct_add, zm_vecMulVec, rank_mulVec, dot_zv,
      dotProduct_comm w y, hw, Int.cast_one, one_smul, zv_zsmul, dotProduct_smul,
      dot_zv, hu, Int.cast_one, smul_eq_mul, mul_one, Int.cast_neg]
    simp [x, sub_eq_add_neg, add_assoc]
  rw [e, mul_left_comm] at k
  have k' := (le_of_mul_le_mul_left (le_trans (mul_one _).le k) p.det_pos)
  have sq : (x - round x)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) _
  linarith

theorem minSq_upper_bounds (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) :
    minSq (p.upper q C) ≤ minSq p ∧
    minSq ((p.upper q C)⁻¹) ≤ minSq q⁻¹ ∧
    minSq (p.upper q C) ≤ 4 * (Fintype.card n : ℝ)^2 * minSq q ∧
    minSq ((p.upper q C)⁻¹) ≤ 4 * (Fintype.card m : ℝ)^2 * minSq p⁻¹ := by
  have e := minSq_le_first (p.upper q C)
  have f := minSq_le_second ((p.upper q C)⁻¹)
  rw [first_upper] at e
  rw [second_upper_inv] at f
  refine ⟨e, f, e.trans ?_, f.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos p).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual p) (minSq_pos q).le
    linear_combination a + 4*b
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos q⁻¹).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual q) (minSq_pos p⁻¹).le
    linear_combination a + 4*b

end OAI.NumberTheory.RankCircuits.Frames
