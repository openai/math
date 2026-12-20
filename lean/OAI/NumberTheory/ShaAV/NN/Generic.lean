module

public import OAI.NumberTheory.ShaAV.NN.Line
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Restriction to a generic line preserves homogeneous independence

Suppose a finite family `f` of multivariate formal series over a field `K`
has no relations with homogeneous polynomial coefficients of equal degree.
Then the series restricted to a generic line through 0 are linearly
independent over `K` (assuming `K` infinite for existence of such lines).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

variable {σ K ι : Type*} [Field K]

/-- Independence against homogeneous polynomials of equal degree. -/
def HomogeneousIndependent [Fintype ι] (f : ι → MvPowerSeries σ K) : Prop :=
  ∀ (d : ℕ) (P : ι → MvPolynomial σ K), (∀ i, (P i).IsHomogeneous d) →
    ∑ i, (P i : MvPowerSeries σ K) * f i = 0 → ∀ i, P i = 0

namespace HomogeneousIndependent

theorem reindex {κ : Type*} [Fintype ι] [Fintype κ] {f : ι → MvPowerSeries σ K}
    (hf : HomogeneousIndependent f) (e : κ ≃ ι) : HomogeneousIndependent (f ∘ e) := by
  intro d P hP hs i
  have h : P (e.symm (e i)) = 0 := by
    apply hf d (fun j => P (e.symm j)) (fun _ => hP _) _ (e i)
    rw [← Equiv.sum_comp e]
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using hs
  simpa using h

variable [Finite σ] {m : ℕ} {f : Fin (m + 1) → MvPowerSeries σ K}

private theorem exists_part_ne_zero (hf : HomogeneousIndependent f) :
    ∃ n, part n (f 0) ≠ 0 := by
  by_contra! h
  have hf0 : f 0 = 0 := by
    ext α
    have := coeff_part α.degree (f 0) α
    rw [h, if_pos rfl] at this
    rw [← this]
    simp
  let P : Fin (m + 1) → MvPolynomial σ K := Fin.cons 1 (fun _ => 0)
  have hP : ∀ i, (P i).IsHomogeneous 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact MvPolynomial.isHomogeneous_one _ _
    | succ i =>
      simp only [P, Fin.cons_succ]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  apply one_ne_zero (α := MvPolynomial σ K)
  exact hf 0 P hP (by simp [P, Fin.sum_univ_succ, hf0]) 0

/-- Use the degree `n` homogeneous parts as coefficients to eliminate the pivot. -/
private def elim (f : Fin (m + 1) → MvPowerSeries σ K) (n : ℕ)
    (j : Fin (m + 1)) : MvPowerSeries σ K :=
  part n (f 0) * f j - part n (f j) * f 0

private theorem independent_elim (hf : HomogeneousIndependent f) {n : ℕ}
    (hn : part n (f 0) ≠ 0) :
    HomogeneousIndependent (fun i : Fin m => elim f n i.succ) := by
  intro d P hP hs i
  let Q : Fin (m + 1) → MvPolynomial σ K :=
    Fin.cons (-(∑ j, P j * part n (f j.succ))) (fun j => P j * part n (f 0))
  have hQ : ∀ j, (Q j).IsHomogeneous (d + n) := by
    intro j
    cases j using Fin.cases with
    | zero =>
      exact (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        (hP i).mul (homogeneous_part _ _)).neg
    | succ j =>
      simp only [Q, Fin.cons_succ]
      exact (hP j).mul (homogeneous_part _ _)
  have ht : ∑ j, (Q j : MvPowerSeries σ K) * f j = 0 := by
    rw [Fin.sum_univ_succ, add_comm]
    simp only [Q, Fin.cons_succ, Fin.cons_zero]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply (-_),
      map_neg, map_sum, neg_mul, Finset.sum_mul, ← sub_eq_add_neg]
    simpa only [elim, mul_sub, Finset.sum_sub_distrib,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_mul, mul_assoc] using hs
  have := hf _ Q hQ ht i.succ
  simp only [Q, Fin.cons_succ] at this
  exact (mul_eq_zero.mp this).resolve_right hn

private theorem independent_of_elim {n : ℕ} {a : σ → K}
    (h0 : (part n (f 0)).eval a ≠ 0)
    (h : LinearIndependent K (fun i : Fin m => line a (elim f n i.succ))) :
    LinearIndependent K (fun i => line a (f i)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc j
  let L : PowerSeries K →ₗ[K] PowerSeries K :=
    LinearMap.mulLeft K (line a (part n (f 0))) -
      (PowerSeries.coeff n).smulRight (PowerSeries.X ^ n * line a (f 0))
  have hL (i : Fin (m + 1)) : L (line a (f i)) = line a (elim f n i) := by
    dsimp only [L]
    rw [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
      elim, map_sub, map_mul, map_mul, line_homogeneous _ (homogeneous_part n (f i)),
      coeff_line, smul_mul_assoc]
  have hc' := congrArg L hc
  simp only [map_sum, map_smul, hL, map_zero] at hc'
  have hzero : elim f n 0 = 0 := sub_self _
  rw [Fin.sum_univ_succ, hzero, map_zero, smul_zero, zero_add] at hc'
  have hs : ∀ i : Fin m, c i.succ = 0 := h _ hc'
  refine Fin.cases ?_ hs j
  rw [Fin.sum_univ_succ] at hc
  simp only [hs, zero_smul, Finset.sum_const_zero, add_zero] at hc
  have := congrArg (PowerSeries.coeff n) hc
  rw [map_smul, coeff_line, smul_eq_mul, map_zero] at this
  exact (mul_eq_zero.mp this).resolve_right h0

private theorem generic_fin {k : ℕ} {g : Fin k → MvPowerSeries σ K}
    (hg : HomogeneousIndependent g) :
    ∃ (d : ℕ) (P : MvPolynomial σ K), P.IsHomogeneous d ∧ P ≠ 0 ∧
      ∀ a : σ → K, P.eval a ≠ 0 → LinearIndependent K (fun i => line a (g i)) := by
  induction k with
  | zero =>
    exact ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, one_ne_zero,
      fun _ _ => linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := hg.exists_part_ne_zero
    obtain ⟨d, P, hp, hne, h⟩ := ih (hg.independent_elim hn)
    refine ⟨d + n, P * part n (g 0), hp.mul (homogeneous_part _ _),
      mul_ne_zero hne hn, fun a ha => ?_⟩
    rw [map_mul, mul_ne_zero_iff] at ha
    exact independent_of_elim ha.2 (h a ha.1)

/-- A homogeneous polynomial testing that restrictions are independent. -/
theorem generic [Fintype ι] {g : ι → MvPowerSeries σ K}
    (hg : HomogeneousIndependent g) :
    ∃ (d : ℕ) (P : MvPolynomial σ K), P.IsHomogeneous d ∧ P ≠ 0 ∧
      ∀ a : σ → K, P.eval a ≠ 0 → LinearIndependent K (fun i => line a (g i)) := by
  let e := Fintype.equivFin ι
  obtain ⟨d, P, hp, hn, h⟩ := generic_fin (hg.reindex e.symm)
  refine ⟨d, P, hp, hn, fun a ha => ?_⟩
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using (h a ha).comp e e.injective

/-- A good direction can be chosen over any infinite subfield,
normalizing a given coordinate. -/
theorem exists_direction [Fintype ι] {g : ι → MvPowerSeries σ K}
    (hg : HomogeneousIndependent g) (F : Subfield K) [Infinite F] (z : σ) :
    ∃ a : σ → K, (∀ i, a i ∈ F) ∧ a z = 1 ∧
      LinearIndependent K (fun i => line a (g i)) := by
  obtain ⟨d, P, hp, hn, h⟩ := hg.generic
  obtain ⟨x, hx, hx'⟩ :
      ∃ x : σ → K, (∀ i, x i ∈ F) ∧ (P * MvPolynomial.X z).eval x ≠ 0 := by
    by_contra! h'
    apply mul_ne_zero hn (MvPolynomial.X_ne_zero z)
    apply MvPolynomial.funext_set (fun _ => F)
    · exact fun _ => Set.infinite_coe_iff.mp (inferInstanceAs (Infinite F))
    · intro x hx
      rw [map_zero]
      exact h' x fun i => hx i (Set.mem_univ i)
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hx'
  refine ⟨(x z)⁻¹ • x, fun i => F.mul_mem (F.inv_mem (hx z)) (hx i),
    inv_mul_cancel₀ hx'.2, h _ ?_⟩
  rw [hp.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx'.2)) hx'.1

end HomogeneousIndependent

end SAV.NN
