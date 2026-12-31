module

public import OAI.ArithmeticGeometry.Langlands.Depth
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div

/-!
Polynomial variation estimates for Tilt transport.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Polynomial Finset

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K]

/-- Weighted coefficient estimate: depth ≥ t at depth s. -/
def Gauss (p : ℕ) (F : K[X]) (s t : ℝ) : Prop :=
  ∀ i : ℕ, Deep p (F.coeff i) (t - i * s)

namespace Gauss

variable {p : ℕ} {F G : K[X]} {x : K} {s t u : ℝ}

lemma constant (h : Deep p x t) : Gauss p (C x) s t := by
  intro i
  cases i with
  | zero => simpa using h
  | succ i => simp

lemma coeff (h : Gauss p F 0 t) (i : ℕ) : Deep p (F.coeff i) t := by
  simpa only [mul_zero, sub_zero] using h i

lemma integral (h : ∀ i : ℕ, Deep p (F.coeff i) 0) : Gauss p F 0 0 :=
  fun i => by rw [mul_zero, sub_zero]; exact h i

variable [Fact p.Prime]

lemma var (h : t ≤ s) : Gauss p (X : K[X]) s t := by
  intro i
  rw [coeff_X]
  split
  · subst i
    rw [Nat.cast_one, one_mul]
    exact deep_one.mono (sub_nonpos.mpr h)
  exact deep_zero

lemma right (h : Gauss p F s t) (le : s ≤ u) : Gauss p F u t :=
  fun i => (h i).mono (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)))

lemma mono (h : Gauss p F s t) (le : u ≤ t) : Gauss p F s u :=
  fun i => (h i).mono (sub_le_sub le le_rfl)

variable [IsUltrametricDist K]

omit [Fact p.Prime] in
lemma add (hf : Gauss p F s t) (hg : Gauss p G s t) : Gauss p (F + G) s t :=
  fun i => by rw [coeff_add]; exact (hf i).add (hg i)

omit [Fact p.Prime] in
lemma sub (hf : Gauss p F s t) (hg : Gauss p G s t) : Gauss p (F - G) s t :=
  fun i => by rw [coeff_sub]; exact (hf i).sub (hg i)

lemma mul (hf : Gauss p F s t) (hg : Gauss p G s u) : Gauss p (F * G) s (t + u) := by
  intro n
  rw [coeff_mul]
  apply deep_sum
  rintro ⟨i, j⟩ h
  have : i + j = n := mem_antidiagonal.mp h
  rw [← this, Nat.cast_add, add_mul, add_sub_add_comm]
  exact (hf i).mul (hg j)

lemma pow0 (hf : Gauss p F s 0) (n : ℕ) : Gauss p (F ^ n) s 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← C_1]
    exact constant deep_one
  | succ n ih => simpa only [add_zero, pow_succ] using ih.mul hf

lemma eval (hf : Gauss p F s t) (hx : Deep p x s) : Deep p (F.eval x) t := by
  rw [eval_eq_sum_range]
  exact deep_sum fun i _ => by simpa only [sub_add_cancel] using (hf i).mul (hx.pow i)

omit [Fact p.Prime] in
lemma cast_deep (n : ℕ) : Deep p (n : K) 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact deep_zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add deep_one

lemma hasse (hf : Gauss p F 0 0) (n : ℕ) : Gauss p (hasseDeriv n F) 0 0 := by
  refine integral fun i => ?_
  rw [hasseDeriv_coeff]
  exact (cast_deep _).mul_of_zero (hf.coeff _)

lemma tay (hf : Gauss p F 0 0) (hx : Deep p x 0) : Gauss p (taylor x F) 0 0 :=
  integral fun i => by rw [taylor_coeff]; exact (hf.hasse i).eval hx

lemma divide (hx : Deep p x 0) (hf : Gauss p ((X - C x) * F) 0 0) :
    Gauss p F 0 0 := by
  refine integral fun i => ?_
  suffices aux : ∀ n j : ℕ, F.natDegree < n + j → Deep p (F.coeff j) 0 from
    aux (F.natDegree + 1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact deep_zero
  | succ n ih =>
    intro j hj
    have h := hf.coeff (j + 1)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h
    simpa only [sub_add_cancel] using h.add (hx.mul_of_zero (ih (j + 1) (by omega)))

/-- Each distinct root contributes its capped contact to the Taylor bound. -/
lemma roots {I : Type} (q : Finset I) (z : I → K) (w : I → ℝ)
    (hf : Gauss p F 0 0) (hs : 0 ≤ s) (hx : Deep p x 0)
    (root : ∀ i ∈ q, F.eval (z i) = 0) (hz : ∀ i ∈ q, Deep p (z i) 0)
    (inj : Function.Injective z)
    (le : ∀ i ∈ q, w i ≤ s) (contact : ∀ i ∈ q, Deep p (x - z i) (w i)) :
    Gauss p (taylor x F) s (∑ i ∈ q, w i) := by
  classical
  induction q using Finset.induction_on generalizing F with
  | empty =>
    rw [sum_empty]
    exact (hf.tay hx).right hs
  | @insert i q hi ih =>
    rw [forall_mem_insert] at root hz le contact
    obtain ⟨F, rfl⟩ := dvd_iff_isRoot.mpr root.1
    rw [sum_insert hi, taylor_mul, map_sub, taylor_X, taylor_C,
      add_sub_assoc, ← map_sub]
    refine ((var le.1).add (constant contact.1)).mul
      (ih (divide hz.1 hf) ?_ hz.2 le.2 contact.2)
    intro j hj
    have h := root.2 j hj
    rw [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_left fun e => hi (inj e ▸ hj)

end Gauss

/-- All Hasse-derivative coefficients with integer depths, vanishing in high degree.
This formulation avoids choosing an unramified coefficient subfield. -/
def Clean (p : ℕ) (F : K[X]) (e : ℕ) : Prop :=
  ∀ k i, (hasseDeriv k F).coeff i ≠ 0 →
    i < e ∧ ∃ n : ℤ, Depth p ((hasseDeriv k F).coeff i) n

namespace Clean

variable {p : ℕ} [Fact p.Prime] {F : K[X]} {e : ℕ} {π x y : K} {s t : ℝ}

private lemma disjoint {i j : ℕ} {n m : ℤ} (hi : i < e) (hj : j < e)
    (h : n + (i:ℝ) * (e : ℝ)⁻¹ = m + (j:ℝ) * (e : ℝ)⁻¹) : i = j := by
  have he : (e:ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  field_simp at h
  have eq : (e:ℤ) * n + i = e * m + j := by
    have z : (e:ℝ) * n + i = e * m + j := by linarith only [h]
    exact_mod_cast z
  have pos : (0:ℤ) ≤ e := by omega
  rcases lt_trichotomy n m with h | rfl | h
  · have := mul_le_mul_of_nonneg_left (show n + 1 ≤ m by omega) pos
    rw [mul_add, mul_one] at this
    omega
  · omega
  · have := mul_le_mul_of_nonneg_left (show m + 1 ≤ n by omega) pos
    rw [mul_add, mul_one] at this
    omega

variable [IsUltrametricDist K]

private lemma pick {I : Type} (f : I → K) (u : Finset I)
    (inj : ∀ i j, ‖f i‖ = ‖f j‖ → f i ≠ 0 → i = j) (hu : u.Nonempty) :
    ∃ i ∈ u, ‖f i‖ = ‖∑ j ∈ u, f j‖ ∧ ∀ j ∈ u, ‖f j‖ ≤ ‖f i‖ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp at hu
  | @insert i u hi ih =>
    rw [sum_insert hi]
    rcases u.eq_empty_or_nonempty with rfl | ne
    · simp
    obtain ⟨j, hj, h, m⟩ := ih ne
    have max : ‖f i + ∑ j ∈ u, f j‖ = max ‖f i‖ ‖f j‖ := by
      by_cases e : f i = 0
      · simp [e, h]
      rw [h]
      exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (fun he => hi ((inj i j (he.trans h.symm) e).symm ▸ hj))
    simp only [max, forall_mem_insert]
    rcases le_total ‖f i‖ ‖f j‖ with le | le
    · exact ⟨j, mem_insert_of_mem hj, (max_eq_right le).symm, le, m⟩
    · exact ⟨i, mem_insert_self _ _, (max_eq_left le).symm, le_rfl, fun k hk => (m k hk).trans le⟩

/-- The terms cannot cancel at the uniformizer. -/
lemma hasse (h : Clean p F e) (hp : Depth p π (e : ℝ)⁻¹)
    (hx : Deep p x (e : ℝ)⁻¹) (k : ℕ) (ht : Deep p ((hasseDeriv k F).eval π) t) :
    Deep p ((hasseDeriv k F).eval x) t := by
  let f := fun i : ℕ => (hasseDeriv k F).coeff i * π ^ i
  have dep (i) (hi : f i ≠ 0) : i < e ∧
      ∃ n : ℤ, Depth p (f i) (n + (i : ℝ) * (e : ℝ)⁻¹) := by
    obtain ⟨lt, n, d⟩ := h k i (left_ne_zero_of_mul hi)
    exact ⟨lt, n, d.mul (hp.pow i)⟩
  have inj (i j) (eq : ‖f i‖ = ‖f j‖) (ne : f i ≠ 0) : i = j := by
    obtain ⟨hi, n, di⟩ := dep i ne
    obtain ⟨hj, m, dj⟩ := dep j (norm_pos_iff.mp (eq ▸ norm_pos_iff.mpr ne))
    exact disjoint hi hj (di.unique (dj.of_norm_eq eq))
  rw [eval_eq_sum_range] at ht ⊢
  obtain ⟨i, _, eq, m⟩ := pick f (range ((hasseDeriv k F).natDegree + 1)) inj
    ⟨0, mem_range.mpr (by omega)⟩
  refine deep_sum fun j hj => ht.of_norm_le (le_trans ?_ ((m j hj).trans eq.le))
  dsimp [f]
  rw [norm_mul, norm_pow, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hx.norm_le_norm hp.shallow) _) (norm_nonneg _)

/-- Move a local Taylor estimate from the uniformizer to a uniform modulus of
variation at the entire uniformizer radius. -/
lemma variation (h : Clean p F e) (hp : Depth p π (e : ℝ)⁻¹) (c : K)
    (g : Gauss p (taylor π (F - C c)) s t)
    (hx : Deep p x (e : ℝ)⁻¹) (hy : Deep p (y - x) s) :
    Deep p (F.eval y - F.eval x) t := by
  rw [map_sub, taylor_C] at g
  have g' : Gauss p (taylor x F - C (F.eval x)) s t := by
    intro k
    rw [coeff_sub]
    by_cases hk : k = 0
    · subst k
      rw [taylor_coeff_zero, coeff_C_zero, sub_self]
      exact deep_zero
    have b := g k
    rw [coeff_sub] at b
    rw [coeff_C, ite_eq_right hk, sub_zero, taylor_coeff] at b ⊢
    exact h.hasse hp hx k b
  have := g'.eval hy
  rwa [eval_sub, taylor_eval_sub, eval_C] at this

end Clean

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport
