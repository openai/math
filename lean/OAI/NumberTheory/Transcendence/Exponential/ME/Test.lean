module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # Modular columns at arbitrary frames

Use weight −1 for X = s + 2πizt and weight 1 for B = E₂ X + 12t.
The level-one slash action transforms these functions linearly through (s, t).
Evaluating all the ME modular columns at a common nonzero (s, t)
gives a linearly independent family of functions on ℍ.

For independence we use:
* Zariski-density of the orbit (proved by shears);
* distinct fibre degrees for distinct frequencies;
* infinitely many values of E₆²/E₄³.

Main definitions: `columns` (linear map), `testFn`. In particular `testFn`
in the Tate frame has ordinary q-expansion from `testCusp`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- Frame parameter (s, t). -/
abbrev Frame := ℂ × ℂ

def xFn (v : Frame) (z : ℍ) := v.1 + ω * z * v.2

def bFn (v : Frame) (z : ℍ) := E2 z * xFn v z + 12 * v.2

variable {k d L : ℕ}

/-- One modular column as a function on ℍ. -/
def column (c : Col k d) (v : Frame) : ℍ → ℂ :=
  c.val (E₄ : ℍ → ℂ) E₆ (xFn v) (bFn v)

lemma column_apply (c : Col k d) (v : Frame) (z : ℍ) :
    column c v z = c.val (E₄ z) (E₆ z) (xFn v z) (bFn v z) := rfl

lemma log_xFn (v : Frame) : LogQ 0 (xFn v) :=
  (LogQ.const _).add (((LogQ.const _).mul LogQ.coe).mul (LogQ.const _))

lemma log_bFn (v : Frame) : LogQ 0 (bFn v) :=
  ((LogQ.of_inQ inQ_E2).mul (log_xFn v)).add (LogQ.const _)

lemma LogQ.pow {f : ℍ → ℂ} (hf : LogQ 0 f) (n : ℕ) : LogQ 0 (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .const 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma log_column (c : Col k d) (v : Frame) : LogQ 0 (column c v) :=
  ((((LogQ.of_inQ inQ_E4).pow _).mul ((LogQ.of_inQ inQ_E6).pow _)).mul ((log_xFn v).pow _)).mul
    ((log_bFn v).pow _)

abbrev Coeff (k d : ℕ) := Col k d → ℂ

/-- Linear combination of columns. -/
def columns (v : Frame) : Coeff k d →ₗ[ℂ] ℍ → ℂ where
  toFun a := ∑ c, a c • column c v
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, smul_smul]

lemma columns_eq (v : Frame) (a : Coeff k d) :
    columns v a = ∑ c, a c • column c v := rfl

lemma columns_apply (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a z = ∑ c, a c * column c v z := by
  rw [columns_eq, Finset.sum_apply]; rfl

lemma log_columns (v : Frame) (a : Coeff k d) : LogQ 0 (columns v a) := by
  change Vanish none 0 _
  rw [columns_eq]
  exact Vanish.sum _ _ (fun c => Vanish.smul _ (log_column c v))

def testVec (P : ArrayCoeff k d L) (r : ℕ) : Coeff k d := fun c => (P.test r c : ℂ)

/-- One test combination in frame v. -/
def testFn (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) : ℍ → ℂ :=
  columns v (testVec P r)

lemma testFn_apply (P : ArrayCoeff k d L) (r : ℕ) (v : Frame) (z : ℍ) :
    testFn P r v z = P.testCusp r (qmap z) (xFn v z) v.2 := by
  rw [testFn, columns_apply]
  simp only [column_apply, bFn, inQ_E2.eq, inQ_E4.eq, inQ_E6.eq]
  rfl

lemma inQ_testFn (P : ArrayCoeff k d L) (r : ℕ) :
    InQ (testFn P r (1, 0)) (fun q => P.testCusp r q 1 0) where
  an hq := by
    unfold ArrayCoeff.testCusp Col.cusp Col.val
    refine Finset.analyticAt_fun_sum _ (fun c _ => analyticAt_const.mul ?_)
    exact ((((inQ_E4.an hq).pow _).mul ((inQ_E6.an hq).pow _)).mul analyticAt_const).mul
      ((((inQ_E2.an hq).mul analyticAt_const).add analyticAt_const).pow _)
  eq z := by rw [testFn_apply]; simp [xFn]

lemma slash_eq_iff {w : ℤ} (γ : SL(2, ℤ)) (f g : ℍ → ℂ) :
    (f ∣[w] γ = g) ↔ (∀ z, f (γ • z) = denom γ z ^ w * g z) := by
  simp only [funext_iff, SL_slash_apply, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ _)), mul_comm _ (denom γ _ ^ w)]

lemma modular_transform {w : ℕ} (f : ModularForm 𝒮ℒ (w : ℤ)) (γ : SL(2, ℤ)) (z : ℍ) :
    f (γ • z) = denom γ z ^ w * f z := by
  rw [(slash_eq_iff γ _ _).mp (modular_slash f γ) z, zpow_natCast]

lemma transform_E4 (γ : SL(2, ℤ)) (z : ℍ) : E₄ (γ • z) = denom γ z ^ 4 * E₄ z :=
  modular_transform E₄ γ z

lemma transform_E6 (γ : SL(2, ℤ)) (z : ℍ) : E₆ (γ • z) = denom γ z ^ 6 * E₆ z :=
  modular_transform E₆ γ z

lemma transform_E2 (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) = denom γ z ^ 2 * E2 z + 12 * (ω)⁻¹ * (γ 1 0 : ℂ) * denom γ z := by
  have h := E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (denom_ne_zero γ z))] at h
  rw [h]
  field_simp [two_pi_I_ne_zero, denom_ne_zero]

lemma coe_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    ↑(γ • z) = ((γ 0 0 : ℂ) * z + γ 0 1) / denom γ z := by
  change (↑((γ : GL (Fin 2) ℝ) • z) : ℂ) = _
  rw [coe_smul_of_det_pos (by simp)]
  simp [num]

lemma det_SL (γ : SL(2, ℤ)) :
    (γ 0 0 : ℂ) * γ 1 1 - (γ 0 1 : ℂ) * γ 1 0 = 1 := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

/-- Frame after slash action. -/
def twist (γ : SL(2, ℤ)) (v : Frame) : Frame :=
  ((γ 1 1 : ℂ) * v.1 + γ 0 1 * (ω) * v.2, (γ 1 0 : ℂ) / (ω) * v.1 + γ 0 0 * v.2)

lemma transform_x (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    xFn v (γ • z) = (denom γ z)⁻¹ * xFn (twist γ v) z := by
  simp only [xFn, twist, coe_smul_SL]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  rw [denom_SL]
  ring

lemma transform_b (γ : SL(2, ℤ)) (v : Frame) (z : ℍ) :
    bFn v (γ • z) = denom γ z * bFn (twist γ v) z := by
  have h : v.2 = denom γ z * (twist γ v).2 - (ω)⁻¹ * (γ 1 0 : ℂ) * xFn (twist γ v) z := by
    rw [denom_SL]
    simp only [xFn, twist]
    generalize hξ : ω = ξ
    have hξn : ξ ≠ 0 := hξ ▸ two_pi_I_ne_zero
    field_simp
    linear_combination -v.2 * ξ * det_SL γ
  unfold bFn
  rw [transform_E2, transform_x, h]
  field_simp [denom_ne_zero, two_pi_I_ne_zero]
  ring

lemma val_scale (c : Col k d) (E4 E6 X B t : ℂ) (ht : t ≠ 0) :
    c.val (t ^ 4 * E4) (t ^ 6 * E6) (t⁻¹ * X) (t * B) = t ^ (12*k) * c.val E4 E6 X B := by
  have h : t ^ (12*k) = t ^ (4 * c.b + 6 * c.a + c.e) * (t ^ c.x)⁻¹ := by
    rw [c.weight, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ ht)]
  simp only [Col.val, mul_pow, ← pow_mul, inv_pow, h, pow_add]
  ring

lemma transform_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) (z : ℍ) :
    columns v a (γ • z) = denom γ z ^ (12*k) * columns (twist γ v) a z := by
  rw [columns_apply, columns_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [column_apply, column_apply, transform_E4, transform_E6, transform_x, transform_b,
    val_scale _ _ _ _ _ _ (denom_ne_zero γ z), mul_left_comm]

lemma slash_columns (γ : SL(2, ℤ)) (v : Frame) (a : Coeff k d) :
    (columns v a) ∣[(12 * k : ℤ)] γ = columns (twist γ v) a := by
  rw [slash_eq_iff]
  intro z
  rw [transform_columns, show (12 * k : ℤ) = ↑(12*k : ℕ) by push_cast; rfl, zpow_natCast]

open ModularGroup in
lemma inversion_test (P : ArrayCoeff k d L) (r : ℕ) (z : ℍ) :
    P.testCusp r (qmap (-1 / z)) 1 0 =
      z ^ (12 * k) * P.testCusp r (qmap z) z (1 / (ω)) := by
  have hS : (↑(S • z) : ℂ) = -1 / z := by rw [coe_smul_SL, denom_SL]; simp [S]
  rw [← hS, ← (inQ_testFn P r).eq (S • z)]
  have hv : twist S (1, 0) = (0, 1/(ω)) := by simp [twist, S]
  have hx : xFn (0, 1/(ω)) z = z := by
    simp only [xFn, zero_add]
    field_simp [two_pi_I_ne_zero]
  rw [testFn, transform_columns, hv, ← testFn, testFn_apply, hx, denom_SL]
  simp [S]

lemma exists_frame (z : ℍ) (X B : ℂ) : ∃ v : Frame, xFn v z = X ∧ bFn v z = B := by
  let t := (B - E2 z * X) / 12
  exact ⟨(X - ω * z * t, t), by dsimp [xFn]; ring, by dsimp [bFn, xFn, t]; ring⟩

lemma x_line (v w : Frame) (t : ℂ) (z : ℍ) :
    xFn (v + t • w) z = xFn v z + t * xFn w z := by
  simp [xFn]; ring

lemma b_line (v w : Frame) (t : ℂ) (z : ℍ) :
    bFn (v + t • w) z = bFn v z + t * bFn w z := by
  simp [bFn, x_line]; ring

lemma x_zero (z : ℍ) : xFn 0 z = 0 := by simp [xFn]
lemma b_zero (z : ℍ) : bFn 0 z = 0 := by simp [bFn, x_zero]

lemma column_scale (c : Col k d) (v : Frame) (t : ℂ) (z : ℍ) :
    column c (t • v) z = t ^ fiberDegree c.1 * column c v z := by
  rw [column_apply, ← zero_add (t • v), x_line, b_line, x_zero, b_zero, column_apply,
    ← c.fiber_degree, pow_add]
  simp only [Col.val, zero_add, mul_pow]
  ring

open Polynomial

lemma column_poly (c : Col k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.natDegree < total d ∧ ∀ t : ℂ, column c (v + t • w) z = p.eval t := by
  let l (a b : ℂ) := C a + X * C b
  refine ⟨C (E₄ z ^ c.b * E₆ z ^ c.a) *
    l (xFn v z) (xFn w z) ^ c.x * l (bFn v z) (bFn w z) ^ c.e, ?_, fun t => ?_⟩
  · apply lt_of_le_of_lt (b := 0 + c.x * 1 + c.e * 1)
    · unfold l
      compute_degree!
    · rw [zero_add, mul_one, mul_one, c.fiber_degree]
      unfold total fiberDegree
      omega
  · simp only [column_apply, Col.val, x_line, b_line, l, eval_mul, eval_C, eval_pow, eval_add, eval_X]

lemma columns_poly (a : Coeff k d) (v w : Frame) (z : ℍ) :
    ∃ p : ℂ[X], p.degree < total d ∧ ∀ t : ℂ, columns (v + t • w) a z = p.eval t := by
  choose p hp he using fun c : Col k d => column_poly c v w z
  refine ⟨∑ c, C (a c) * p c, ?_, fun t => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun c _ => by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt ((hp c).trans_le hn), mul_zero]
  · simp only [columns_apply, he, eval_finsetSum, eval_mul, eval_C]

section Density

variable (a : Coeff k d)

private lemma zero_twist {v : Frame} (h : columns v a = 0) (γ : SL(2, ℤ)) :
    columns (twist γ v) a = 0 := by
  rw [← slash_columns, h]; ext; simp [SL_slash_apply]

private lemma zero_line (v w : Frame)
    (h : Set.Infinite {t : ℂ | columns (v + t • w) a = 0}) (t : ℂ) :
    columns (v + t • w) a = 0 := by
  ext z
  obtain ⟨p, -, he⟩ := columns_poly a v w z
  have hp := p.eq_zero_of_infinite_isRoot (h.mono fun t ht => (he t).symm.trans (congrFun ht z))
  rw [he, hp, eval_zero, Pi.zero_apply]

private lemma zero_swap {x y : ℂ} (h : columns (x, y) a = 0) :
    columns (-(ω) * y, x / (ω)) a = 0 := by
  have he : twist ModularGroup.S (x, y) = (-(ω) * y, x / (ω)) := by
    simp [twist, ModularGroup.S, div_eq_mul_inv]; ring
  rw [← he]; exact zero_twist a h _

/-- Extend integer upper shears to complex shears. -/
private lemma zero_shear {x y : ℂ} (hy : y ≠ 0) (h : columns (x, y) a = 0) (u : ℂ) :
    columns (u, y) a = 0 := by
  have hh : Set.Infinite {t : ℂ | columns ((x, y) + t • (ω * y, 0)) a = 0} := by
    refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))).mono ?_
    rintro _ ⟨n, rfl⟩
    let γ : SL(2, ℤ) := ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩
    have he : (x, y) + (n : ℂ) • (ω * y, 0) = twist γ (x, y) := by
      ext <;> simp [twist, γ, mul_assoc]
    exact show columns _ a = 0 by rw [he]; exact zero_twist a h _
  have he : (u, y) = (x, y) + ((u-x)/(ω * y)) • (ω * y, 0) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        div_mul_cancel₀ _ (mul_ne_zero two_pi_I_ne_zero hy)]
      abel
    · simp
  rw [he]
  exact zero_line a _ _ hh _

lemma zero_all_frames {v : Frame} (hv : v ≠ 0) (h : columns v a = 0) (w : Frame) :
    columns w a = 0 := by
  obtain ⟨x, y, hy, hxy⟩ : ∃ x y, y ≠ 0 ∧ columns (x, y) a = 0 := by
    rcases v with ⟨x, y⟩
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun he => hv (Prod.ext he hy)
      exact ⟨_, _, div_ne_zero hx two_pi_I_ne_zero, zero_swap a h⟩
    · exact ⟨x, y, hy, h⟩
  rcases w with ⟨s, t⟩
  have he (u : ℂ) : (s, (0 : ℂ)) + u • ((0 : ℂ), (1 : ℂ)) = (s, u) := by ext <;> simp
  rw [← he]
  apply zero_line
  refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_
  intro u hu
  change columns _ a = 0
  rw [he]
  have hh := zero_swap a (zero_shear a hy hxy (u * (ω)))
  rw [mul_div_cancel_right₀ _ two_pi_I_ne_zero] at hh
  exact zero_shear a hu hh s

end Density

section Extraction

private lemma extract {ι : Type} [Fintype ι] (n : ι → ℕ) (hinj : Function.Injective n)
    (b : ι → ℂ) (s : Set ℂ) (hs : s.Infinite)
    (h : ∀ x ∈ s, ∑ i, b i * x ^ n i = 0) (i : ι) :
    b i = 0 := by
  classical
  have he : ∑ j, C (b j) * X ^ n j = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hs.mono fun x hx => by
      simpa only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C,
        eval_pow, eval_X] using h x hx
  have hz := congrArg (fun p => coeff p (n i)) he
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hinj.eq_iff] using hz

private lemma extract_modular_part (a : Coeff k d) (h : ∀ v, columns v a = 0)
    (z : ℍ) (j e : Fin d) :
    ∑ n : Fin k, a (j, e, n) * (E₄ z ^ Col.b (j, e, n) * E₆ z ^ Col.a (j, e, n)) = 0 := by
  let b (c : Col k d) := a c * (E₄ z ^ c.b * E₆ z ^ c.a)
  apply extract (fun e : Fin d => 2 * e.val) _ (fun e => ∑ n, b (j, e, n)) _ Set.infinite_univ _ e
  · intro e e' he
    dsimp at he
    exact Fin.ext (by omega)
  intro u _
  apply extract fiberDegree _ (fun j => ∑ e, (∑ n, b (j, e, n)) * u ^ (2 * e.val))
    _ Set.infinite_univ _ j
  · intro i i' he
    unfold fiberDegree at he
    exact Fin.ext (by omega)
  intro t _
  obtain ⟨v, hx, hb⟩ := exists_frame z t (t*u)
  have hv : columns v a z = 0 := congrFun (h v) z
  rw [← hv, columns_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  change b c * u ^ c.e * t ^ fiberDegree c.1 = a c * column c v z
  rw [column_apply, hx, hb, ← c.fiber_degree, pow_add, Col.val, mul_pow]
  dsimp only [b]
  ring

lemma infinite_values :
    ((fun z => E₆ z ^ 2 / E₄ z ^ 3) '' {z | E₄ z ≠ 0}).Infinite := by
  have ht : Tendsto (fun z => E₆ z ^ 2 / E₄ z ^ 3) atImInfty (𝓝 1) := by
    simpa using! (tendsto_E6.pow 2).div (tendsto_E4.pow 3) (by simp)
  intro h
  obtain ⟨z, hz, he⟩ := h.isClosed.mem_of_tendsto ht ((tendsto_E4.eventually_ne one_ne_zero).mono
    fun z hz => ⟨z, hz, rfl⟩)
  change E₆ z ^ 2 / E₄ z ^ 3 = 1 at he
  rw [div_eq_one_iff_eq (pow_ne_zero _ hz)] at he
  exact discriminant_ne_zero z (by rw [discriminant_eq_E₄_cube_sub_E₆_sq, he, sub_self, zero_div])

end Extraction

/-- Injectivity at every nonzero frame. -/
theorem columns_injective {v : Frame} (hv : v ≠ 0) :
    Function.Injective (columns (k := k) (d := d) v) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  funext ⟨j, e, n⟩
  refine extract Fin.val Fin.val_injective (fun n => a (j, e, n)) _ infinite_values ?_ n
  rintro _ ⟨z, hz, rfl⟩
  change E₄ z ≠ 0 at hz
  let m := 3 * k + (d + j.val - e.val)
  apply (mul_eq_zero.mp (show _ * E₄ z ^ m = 0 from ?_)).resolve_right (pow_ne_zero _ hz)
  rw [Finset.sum_mul, ← extract_modular_part a (zero_all_frames a hv h) z j e]
  refine Finset.sum_congr rfl fun n _ => ?_
  let c : Col k d := (j, e, n)
  have hm : m = c.b + 3 * n.val := by dsimp [c, m, Col.b]; omega
  change a c * (E₆ z ^ 2 / E₄ z ^ 3) ^ n.val * E₄ z ^ m =
    a c * (E₄ z ^ c.b * E₆ z ^ (2 * n.val))
  rw [hm, pow_add, pow_mul, pow_mul, div_pow]
  field_simp

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
