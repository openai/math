module

public import OAI.NumberTheory.Langlands.JensenTest.AC
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Interpolating a Jensen center

Given analytic functions satisfying the logarithmic Jensen inequality,
we can interpolate their center values simultaneously. Given upper weight
`g`, each sample gets a coefficient c with log ‖c‖ ≤ avg g - g(sample)
up to arbitrarily small slack. We use only as many samples as functions,
via ultrametric pivot elimination.
-/

public section

namespace OAI.NumberTheory.Langlands.JensenTest.AC

open Real

variable {Ω K : Type} [TopologicalSpace Ω] [NormedField K]
  {J : JensenTest Ω} {R : Subalgebra K (Ω → K)} (h : J.AC R)

include h

private lemma pivot {f : Ω → K} (hf : f ∈ R)
    {g : Ω → ℝ} (hg : HasBound g) {ε : ℝ} (hε : 0 < ε) :
    ∃ z p, p ∈ R ∧ (∀ x, f x = p x * f z) ∧
      (∀ x, ‖p x‖ ≤ exp (g x - g z + ε)) := by
  by_cases e : ∀ x, f x = 0
  · exact ⟨J.center, 0, R.zero_mem, fun x => by simp [e],
      fun x => by simp [(exp_pos _).le]⟩
  obtain ⟨y, hy⟩ := not_forall.mp e
  have : Nonempty Ω := ⟨y⟩
  let v (x : Ω) := ‖f x‖ * exp (-g x)
  have hv : HasBound v := by
    obtain ⟨c,hc⟩ := hg.neg.upper
    exact (h.bounded hf).norm.mul (.of_le (fun x => (exp_pos _).le)
      (fun x => exp_le_exp.mpr (hc x)))
  have pos : 0 < iSup v := (show 0 < v y by unfold v; positivity).trans_le
    (le_ciSup hv.bddAbove y)
  obtain ⟨z, hz⟩ := exists_lt_of_lt_ciSup
    (div_lt_self pos (one_lt_exp_iff.mpr hε))
  have hz' : 0 < v z := (div_pos pos (exp_pos _)).trans hz
  have ne : f z ≠ 0 := by rintro hfz; simp [v,hfz] at hz'
  refine ⟨z, fun x => f x * (f z)⁻¹, R.mul_mem hf (R.algebraMap_mem _),
    fun x => by rw [mul_assoc, inv_mul_cancel₀ ne, mul_one], fun x => ?_⟩
  have up := (le_ciSup hv.bddAbove x).trans
    ((div_lt_iff₀ (exp_pos _)).mp hz).le
  unfold v at up
  rw [norm_mul, norm_inv, exp_add, exp_sub]
  rw [exp_neg, exp_neg] at up
  field_simp at up ⊢
  linarith

theorem interpolate (na : IsNonarchimedean (norm : K → ℝ))
    {g : Ω → ℝ} (hg : HasBound g)
    {n : ℕ} {f : Fin n → Ω → K} (hf : ∀ i, f i ∈ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Fin n → Ω) (c : Fin n → K),
      (∀ i, ‖c i‖ ≤ exp (J.source g - g (w i) + ε)) ∧
      ∀ j, f j J.center = ∑ i, c i * f j (w i) := by
  induction n generalizing ε with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨z,p,hp,he,hb⟩ := h.pivot (hf 0) hg (half_pos hε)
    let r (j : Fin (n+1)) (x : Ω) := f j x - p x * f j z
    have hr (j) : r j ∈ R :=
      R.sub_mem (hf j) (R.mul_mem hp (R.algebraMap_mem _))
    obtain ⟨w,c,hc,eqn⟩ := ih (fun i => hr i.succ) (half_pos hε)
    let s (i) := c i * p (w i)
    refine ⟨Fin.cons z w, Fin.cons (p J.center - ∑ i, s i) c, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | succ i =>
        rw [Fin.cons_succ, Fin.cons_succ]
        exact (hc i).trans (exp_le_exp.mpr (by linarith))
      | zero =>
        rw [Fin.cons_zero, Fin.cons_zero, sub_eq_add_neg]
        refine (na ..).trans (max_le ?_ ?_)
        · have H := h.log_mean hp ((hg.sub (.const _)).add (.const _)) hb
          rw [Mean.add, Mean.sub, Mean.const, Mean.const] at H
          exact H.trans (exp_le_exp.mpr (by linarith))
        · rw [norm_neg]
          suffices ∀ t : Finset (Fin n), ‖∑ i ∈ t, s i‖ ≤ exp (J.source g - g z + ε)
            from this _
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using (exp_pos _).le
          | @insert i t hi ih =>
            rw [Finset.sum_insert hi]
            refine (na ..).trans (max_le ?_ ih)
            unfold s
            rw [norm_mul]
            refine (mul_le_mul (hc i) (hb _) (norm_nonneg _) (exp_pos _).le).trans ?_
            rw [← exp_add]; apply exp_le_exp.mpr; linarith
    · intro j
      have E : r j J.center = ∑ i, c i * r j (w i) := by
        cases j using Fin.cases with
        | zero =>
          have hr0 x : r 0 x = 0 := sub_eq_zero.mpr (he x)
          simp [hr0]
        | succ i => exact eqn i
      simp only [r, mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at E
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, s]
      linear_combination E

end OAI.NumberTheory.Langlands.JensenTest.AC
