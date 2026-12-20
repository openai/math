module

public import OAI.NumberTheory.RankCircuits.SPD.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)

variable (p q : SPD n)
section
omit [DecidableEq n]

instance : PartialOrder (SPD n) where
  le p q := ∀ x, p.eval x ≤ q.eval x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k x := le_trans (h x) (k x)
  le_antisymm _ _ h k := ext_eval fun x => le_antisymm (h x) (k x)

theorem le_iff_eval : p ≤ q ↔ ∀ x, p.eval x ≤ q.eval x := Iff.rfl

theorem le_iff_posSemidef : p ≤ q ↔ (q.mat - p.mat).PosSemidef := by
  rw [le_iff_eval, posSemidef_iff_dotProduct_mulVec]
  rw [and_iff_right (q.posDef.isHermitian.sub p.posDef.isHermitian)]
  simp [sub_mulVec, dotProduct_sub, eval]

theorem scale_mono {p q : SPD n} {s t : ℝ} (h : p ≤ q) (le : s ≤ t) :
    p.scale s ≤ q.scale t := by
  intro x
  simpa only [eval_scale] using
    mul_le_mul (Real.exp_le_exp.mpr le) (h x) (p.eval_nonneg _) (Real.exp_pos _).le

end

theorem pull_mono (g : GL n ℝ) {p q : SPD n} (h : p ≤ q) : p.pull g ≤ q.pull g := by
  intro x
  rw [eval_pull, eval_pull]; exact h _

theorem pull_le_pull_iff (g : GL n ℝ) : p.pull g ≤ q.pull g ↔ p ≤ q :=
  ⟨fun h => by simpa using pull_mono g⁻¹ h, pull_mono g⟩

theorem diagE_le_diagE_iff (u v : n → ℝ) : diagE u ≤ diagE v ↔ u ≤ v := by
  constructor
  · intro h i
    simpa [mat_diagE] using h (Pi.single i 1)
  · intro h x
    rw [eval_diagE, eval_diagE]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h i)) (sq_nonneg _)

theorem flat_le_flat_iff (g : GL n ℝ) (u v : n → ℝ) :
    flat g u ≤ flat g v ↔ u ≤ v := by
  rw [flat, flat, pull_le_pull_iff, diagE_le_diagE_iff]

theorem inv_le_inv_iff : p⁻¹ ≤ q⁻¹ ↔ q ≤ p := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [inv_flat, inv_flat, flat_le_flat_iff, flat_le_flat_iff, neg_le_neg_iff]

theorem chord_mono {p q : SPD n} (h : p ≤ q) : Monotone (p.chord q) := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [flat_le_flat_iff] at h
  intro s t st
  simpa only [chord_flat, flat_le_flat_iff, smul_zero, zero_add] using
    (show s • b ≤ t • b from fun i => mul_le_mul_of_nonneg_right st (h i))

theorem logdet_mono {p q : SPD n} (h : p ≤ q) : p.logdet ≤ q.logdet := by
  obtain ⟨g,a,b,rfl,rfl⟩ := exists_flat p q
  rw [flat_le_flat_iff] at h
  rw [logdet_flat, logdet_flat, add_le_add_iff_left]
  exact Finset.sum_le_sum fun i _ => h i

theorem le_scale_dist : p ≤ q.scale (dist p q) := by
  intro x
  rw [eval_scale, dist_comm]
  exact eval_le ..

theorem dsq_le_of_scale {p q : SPD n} {r : ℝ} (h : p ≤ q.scale r) (k : q ≤ p.scale r) :
    p.dsq q ≤ Fintype.card n * r^2 := by
  obtain ⟨g,b,rfl,rfl⟩ := exists_flat_zero p q
  rw [scale_flat, flat_le_flat_iff] at h k
  rw [dsq_flat, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  specialize h i
  specialize k i
  simp at *
  exact sq_le_sq' (by linarith) k

omit [DecidableEq n] in
theorem eval_add_le (x y : n → ℝ) {a : ℝ} (ha : 0 < a) :
    p.eval (x+y) ≤ (1+a) * p.eval x + (1+a⁻¹) * p.eval y := by
  have h := p.eval_nonneg (-a • x + y)
  rw [eval_add, eval_smul, smul_dotProduct, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ha
  rw [eval_add, mul_add a ((1+a)*_), ← mul_assoc a (1+a⁻¹), mul_add a 1, mul_inv_cancel₀ ha.ne']
  linear_combination h

omit [DecidableEq n] in
theorem eval_cauchy (x y : n → ℝ) :
    (x ⬝ᵥ p.mat *ᵥ y)^2 ≤ p.eval x * p.eval y := by
  by_cases hx : x = 0
  · simp [hx]
  let z := x ⬝ᵥ p.mat *ᵥ y
  have h := p.eval_nonneg ((-z) • x + p.eval x • y)
  rw [eval_add, eval_smul, eval_smul, smul_dotProduct, mulVec_smul, dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  unfold z at h
  apply le_of_mul_le_mul_left _ (p.eval_pos hx)
  linear_combination h

omit [DecidableEq n] in
theorem entry_sq_le (i j : n) : p.mat i j ^ 2 ≤ p.mat i i * p.mat j j := by
  classical
  simpa using p.eval_cauchy (Pi.single i 1) (Pi.single j 1)

theorem eval_dual (x y : n → ℝ) :
    (x ⬝ᵥ y)^2 ≤ p.eval x * p⁻¹.eval y := by
  have e : p.mat *ᵥ (p⁻¹.mat *ᵥ y) = y := by
    rw [← val_gl, ← val_gl, gl_inv, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h := p.eval_cauchy x (p⁻¹.mat *ᵥ y)
  unfold eval at h
  rwa [e, dotProduct_comm (_ *ᵥ _) y] at h

end OAI.NumberTheory.RankCircuits.SPD
