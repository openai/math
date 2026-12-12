module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.Nullstellensatz

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

/-- Turn a vector of bounded exponents into a multiexponent. -/
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl

theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)

local notation "n" => Fintype.card ι

section
variable [Field K]

open Classical in
/-- Fundamental polynomials for interpolation on the grid. -/
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin n, monomial (toExp e) (∏ b : B, lagrange n (z b) (e b) (i b))

variable (z : B → ι → K) (i : B → ι)

theorem coeff_toExp_mvL (e : B → Fin n) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange n (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin n, toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < n := by
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * (n - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin n, x b ^ j.val * lagrange n (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin n, z b (j b) ^ k.val * lagrange n (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander n (z b) * lagrange n (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Interpolation formula on a box grid. -/
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * (n * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..

end OAI.NumberTheory.Transcendence.Grid
