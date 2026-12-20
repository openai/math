module

public import OAI.NumberTheory.RankCircuits.SPD.Order
public import OAI.NumberTheory.RankCircuits.SPD.Arrow
public import OAI.NumberTheory.RankCircuits.SPD.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)


/-! ## Difference Gram representation -/

theorem gram_difference {p q : SPD n} (h : p ≤ q) :
    ∃ X : Matrix n n ℝ, q.mat = p.mat + Xᵀ * X := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [flat_le_flat_iff] at h
  let D := diagonal fun i => √(exp (b i) - exp (a i))
  have e : (diagE b).mat = (diagE a).mat + Dᵀ * D := by
    rw [mat_diagE, mat_diagE, diagonal_transpose, diagonal_mul_diagonal,
      diagonal_add]
    congr 1
    ext i
    have z : 0 ≤ exp (b i) - exp (a i) := sub_nonneg.mpr (Real.exp_le_exp.mpr (h i))
    simp [Real.mul_self_sqrt z]
  refine ⟨D * g.val, ?_⟩
  simp [flat, mat_pull, e, mul_add, add_mul, mul_assoc]

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem gram_difference_embed (e : n ↪ m) {p q : SPD n} (h : p ≤ q) :
    ∃ X : Matrix m n ℝ, q.mat = p.mat + Xᵀ * X := by
  obtain ⟨Y,d⟩ := gram_difference h
  let P : Matrix m n ℝ := Matrix.of fun i j => if i = e j then 1 else 0
  have pe : Pᵀ * P = 1 := by
    ext
    simp [P, Matrix.mul_apply, Matrix.one_apply]; simp [eq_comm]
  refine ⟨P * Y, ?_⟩
  rw [d, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, pe, Matrix.one_mul]

@[simp] theorem inv_one : (1 : SPD n)⁻¹ = 1 := gl_injective (by simp)

/-! ## Midpoint manufacturing -/

theorem first_pull_block (E : SPD (n ⊕ m)) (a : GL n ℝ) (b : GL m ℝ) :
    (E.pull (glBlock a b)).first = E.first.pull a := by
  obtain ⟨p,q,D,rfl⟩ := E.exists_upper
  rw [pull_upper_block, first_upper, first_upper]

theorem first_pull_upper (E : SPD (n ⊕ m)) (C : Matrix n m ℝ) :
    (E.pull (upperGL C)).first = E.first := by
  obtain ⟨p,q,D,rfl⟩ := E.exists_upper
  rw [pull_upper_upper, first_upper, first_upper]

private theorem exists_double_block (e : n ↪ m) {p T : SPD n} (h : p ≤ T) (q : SPD m) :
    ∃ x y : SPD (n ⊕ m), x.first = T ∧ y.first = T ∧ x.chord y (1/2) = p.block q := by
  let E := p.block q
  let r := T.pull p.gl⁻¹
  have hr : T⁻¹ ≤ r := by
    have w := pull_mono p.gl⁻¹ h
    have : p.pull p.gl⁻¹ = p⁻¹ := gl_injective (by simp [gl_pull, star_inv])
    rw [this] at w
    exact ((inv_le_inv_iff _ _).mpr h).trans w
  obtain ⟨X,H⟩ := gram_difference_embed e hr
  let x := T.upper 1 Xᵀ
  have u : x⁻¹.first = r := by
    apply ext_eval
    intro v
    unfold x
    rw [eval_first, eval_upper_inv, transpose_transpose, zero_sub, eval_neg, inv_one,
      eval_one, eval, eval, H, add_mulVec, dotProduct_add, ← mulVec_mulVec]
    rw [dotProduct_mulVec _ Xᵀ, vecMul_transpose]
  refine ⟨x,x.chord E 2,first_upper ..,?_,?_⟩
  · rw [chord_two, show E.gl = _ from gl_block p q, first_pull_block, u]
    exact inv_pull_cancel ..
  · simpa using chord_chord x E 0 2 (1/2)

/-- Any majorant of the leading block can occur as the leading block of
*both* endpoints of a chord centered at the original, given enough spare dimension. -/
theorem exists_double (e : n ↪ m) {E : SPD (n ⊕ m)} {T : SPD n} (h : E.first ≤ T) :
    ∃ x y : SPD (n ⊕ m), x.first = T ∧ y.first = T ∧ x.chord y (1/2) = E := by
  obtain ⟨p,q,D,rfl⟩ := E.exists_upper
  rw [first_upper] at h
  obtain ⟨x,y,hx,hy,d⟩ := exists_double_block e h q
  exact ⟨x.pull (upperGL D), y.pull (upperGL D), (first_pull_upper ..).trans hx,
    (first_pull_upper ..).trans hy, by rw [← pull_chord, d]; rfl⟩

omit [DecidableEq n] [DecidableEq m] in
theorem blocks_apply {k l : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix k n R) (B : Matrix k m R) (C : Matrix l n R) (D : Matrix l m R)
    (x : n → R) (y : m → R) :
    fromBlocks A B C D *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by rw [fromBlocks_mulVec]; rfl

theorem exists_frame_first {E : SPD (n ⊕ m)} {a : GL n ℝ}
    (ha : E.first = (1 : SPD n).pull a) :
    ∃ g : GL (n ⊕ m) ℝ, E = (1 : SPD (n ⊕ m)).pull g ∧
      ∀ x, g.val *ᵥ Sum.elim x 0 = Sum.elim (a.val *ᵥ x) 0 := by
  obtain ⟨p,q,D,rfl⟩ := E.exists_upper
  rw [first_upper] at ha
  obtain ⟨b,rfl⟩ := q.exists_pull_one
  refine ⟨glBlock a b * upperGL D, ?_, ?_⟩
  · rw [ha, upper, ← pull_block, block_one, pull_pull]
  · simp [val_glBlock, val_upperGL, ← mulVec_mulVec, blocks_apply]

/-! ## Further block formulas -/

variable (p : SPD n) (q : SPD m)

@[simp] theorem first_block : (p.block q).first = p := SPD.ext rfl
@[simp] theorem second_block : (p.block q).second = q := SPD.ext rfl

theorem scale_block (t : ℝ) : (p.block q).scale t = (p.scale t).block (q.scale t) := by
  ext (_|_) (_|_) <;> simp [mat_scale, mat_block]

theorem arrow_block (x : n → ℝ) (t : ℝ) :
    (p.block q).arrow (Sum.elim x 0) t = (p.arrow x t).block q := by
  ext (_|_) (_|_) <;>
    simp [mat_arrow, eval_block, mat_block, vecMulVec, blocks_apply]

@[fun_prop]
theorem continuous_block {α : Type*} [TopologicalSpace α]
    {p : α → SPD n} {q : α → SPD m} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => (p x).block (q x) := by
  rw [← continuous_mat_iff]
  simp only [mat_block]
  fun_prop

@[fun_prop] theorem continuous_restrict (e : m ↪ n) :
    Continuous fun p : SPD n => p.restrict e := by
  rw [← continuous_mat_iff]
  simp only [mat_restrict]
  fun_prop

@[fun_prop] theorem continuous_first : Continuous (first (n := n) (m := m)) :=
  continuous_restrict _

@[fun_prop] theorem continuous_second : Continuous (second (n := n) (m := m)) :=
  continuous_restrict _

@[fun_prop] theorem continuous_relabel (e : n ≃ m) :
    Continuous fun p : SPD n => p.relabel e := continuous_restrict _

end OAI.NumberTheory.RankCircuits.SPD
