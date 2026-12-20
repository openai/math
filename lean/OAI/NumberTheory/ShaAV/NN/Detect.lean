module

public import OAI.NumberTheory.ShaAV.NN.ConeHeight
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Expansion at a regular point is injective on forms

Successively setting variables to zero produces a chain of primes.
-/

public section
set_option autoImplicit false

open MvPolynomial

namespace SAV.NN.Cone

variable [SmoothKit] {X : AV}

lemma height_add_card {σ : Type} (s : Finset σ) (ξ : X.Arc σ)
    (h : ∀ i ∈ s, ∃ a u, IsUnit u ∧ eval ξ a = u * MvPowerSeries.X i) :
    (m ξ).height + s.card ≤ X.g + 1 := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty => simpa using height_le ξ
  | @insert i s hi ih =>
    let φ := MvPowerSeries.rescaleAlgHom fun j => if j = i then 0 else (1 : ℂ)
    have hφ j : φ (MvPowerSeries.X j) = if j = i then 0 else MvPowerSeries.X j := by
      unfold φ
      rw [MvPowerSeries.rescaleAlgHom, MvPowerSeries.substAlgHom_X]
      change (if j = i then 0 else (1 : ℂ)) • MvPowerSeries.X (R := ℂ) j = _
      split <;> simp
    have he a : eval (ξ.map φ) a = φ (eval ξ a) := by
      obtain ⟨f, rfl⟩ := mk_surjective a
      rw [eval_mk, eval_mk, comp_aeval_apply]
      rfl
    have hlt : m ξ < m (ξ.map φ) := by
      constructor
      · intro b (hb : eval ξ b = 0)
        change eval _ _ = 0
        rw [he, hb, map_zero]
      · intro hl
        obtain ⟨a, u, hu, ha⟩ := h i (by simp)
        have : eval (ξ.map φ) a = 0 := by rw [he, ha, map_mul, hφ, if_pos rfl, mul_zero]
        have : eval ξ a = 0 := hl this
        exact mul_ne_zero hu.ne_zero (nonZeroDivisors.ne_zero MvPowerSeries.X_mem_nonzeroDivisors)
          (ha.symm.trans this)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℕ∞),
      ← add_assoc]
    have := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
    apply le_trans (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime hlt) _)
    apply ih
    intro j hj
    obtain ⟨a, u, hu, ha⟩ := h j (by simp [hj])
    exact ⟨a, φ u, hu.map φ, by rw [he, ha, map_mul, hφ, if_neg (ne_of_mem_of_not_mem hj hi)]⟩

lemma arc_height (p : X.Params) {x : X} (hx : p.Reg x) : (m (p.arc x)).height ≤ 1 := by
  have h := height_add_card Finset.univ (p.arc x)
  rw [Finset.card_univ, Fintype.card_fin, add_comm _ (1 : ℕ∞)] at h
  apply (ENat.add_le_add_iff_right (by simp : (X.g : ℕ∞) ≠ ⊤)).mp
  apply h
  intro i _
  let u := (p.arc x).coord X.den
  have hu : IsUnit u := (p.arc x).unit_coord (by simpa using hx.1)
  refine ⟨mk X ((∑ j, C (p.mat i j) * MvPolynomial.X j) -
    MvPolynomial.X X.den * C (p.eval x i)), u, hu, ?_⟩
  rw [eval_mk, map_sub, map_mul, aeval_X, aeval_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self_apply, map_sum, sub_eq_iff_eq_add, ← mul_add, ← p.evalInf_arc hx,
    AV.Params.evalInf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_X, PV.Inf.aff, mul_left_comm, mul_left_comm u,
    Ring.mul_inverse_cancel _ hu, mul_one]

lemma detect (p : X.Params) {x : X} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : aeval (p.arc x).coord f = 0) : X.ev f = 0 := by
  by_contra hne
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin X.g) ℂ)
  obtain ⟨q, _, hq, hh⟩ := exists_lt (p.arc x)
  have hl := one_le_height hf hne (hh hf ((mk_mem _).mpr h))
  have : (1 : ℕ∞) + 1 ≤ 1 :=
    (add_le_add_left hl _).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hq).trans (arc_height p hx))
  exact absurd this (by norm_num)

end SAV.NN.Cone
