module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# An integral Frobenius basis

Construct a basis of vectors fixed under the combined action of a permutation
and Frobenius. Start from the identity matrix, replacing columns one at
a time, preserving nonsingularity. To replace coordinate vector e, use the
construction
`∑ i < n, x^(p^i) σ^i(e)` where σ has order n, and x ranges over roots
of `x^(p^n) = x`. Determinant as a polynomial in x cannot vanish on all
these roots by degree and by its nonzero linear coefficient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape.FrobeniusBasis

open Polynomial Matrix

variable (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [IsAlgClosed k]
variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma fixed (n : ℕ) (hn : 0 < n) (c : ℕ → k) (hc : c 0 ≠ 0) :
    ∃ x : k, x ^ p ^ n = x ∧ (∑ i ∈ Finset.range n, c i * x ^ p ^ i) ≠ 0 := by
  have p1 : 1 < p := (Fact.out : p.Prime).one_lt
  have m1 := one_lt_pow₀ p1 hn.ne'
  let f := ∑ i ∈ Finset.range n, monomial (p ^ i) (c i)
  have fc : f.coeff 1 = c 0 := by
    unfold f
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem 0 (by simpa)]
    · simp
    · intro i _ hi
      simp [coeff_monomial, p1.ne', hi]
  have fn : f ≠ 0 := by
    intro h; simp [h] at fc; exact hc fc.symm
  have fd : f.natDegree < p ^ n := by
    rw [← Nat.le_sub_one_iff_lt (by omega)]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt
      (pow_lt_pow_right₀ p1 (Finset.mem_range.mp hi)))

  let g : k[X] := X ^ p ^ n - X
  have dg : g.natDegree = p ^ n :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simpa using m1)).trans (by simp)
  have dn : g.Separable := by
    simp [Separable, g, derivative_X_pow, hn.ne']
    exact ⟨0, -1, by simp⟩
  by_contra! h
  apply (not_le.mpr fd)
  calc p ^ n = g.roots.card := dg.symm.trans ((IsAlgClosed.splits g).natDegree_eq_card_roots)
       _ ≤ f.roots.card := ?_
       _ ≤ f.natDegree := card_roots' _
  apply Multiset.card_le_card
  apply (Multiset.le_iff_subset (nodup_roots dn)).mpr
  intro x hx
  have hz := isRoot_of_mem_roots hx
  simp [g, IsRoot, sub_eq_zero] at hz
  rw [mem_roots fn]
  simpa [f, IsRoot, eval_finsetSum] using h x hz

private def Compatible (σ : Equiv.Perm E) (j : E) (v : E → k) : Prop :=
  (∀ i, v i ^ p = v (σ i)) ∧ (∀ i, ¬σ.SameCycle i j → v i = 0)

private lemma replace (σ : Equiv.Perm E) (j : E) (l : (E → k) →ₗ[k] k)
    (hl : l (Pi.single j 1) ≠ 0) :
    ∃ v, Compatible p σ j v ∧ l v ≠ 0 := by
  let n := orderOf σ
  let e (i : ℕ) : E → k := Pi.single ((σ^i) j) 1
  obtain ⟨x, hx, hn⟩ := fixed p n (orderOf_pos σ) (fun i => l (e i)) (by simpa [e])
  let w i := x ^ p ^ i • e i
  have succ (a : ℕ) (i) : w a i ^ p = w (a+1) (σ i) := by
    simp [w, e, Pi.single_apply, pow_succ' σ, pow_succ p, pow_mul]
    split <;> simp [(Fact.out : p.Prime).ne_zero]
  refine ⟨∑ i ∈ Finset.range n, w i, ⟨fun i => ?_,fun i h => ?_⟩, ?_⟩
  · have wn : w n = w 0 := by simp [w,e,hx,show σ ^ n = 1 from pow_orderOf_eq_one σ]
    simp only [Finset.sum_apply, sum_pow_char, succ]
    have eq := (Finset.sum_range_succ' (fun a => w a (σ i)) n).symm.trans
      (Finset.sum_range_succ _ _)
    rw [wn] at eq
    exact add_right_cancel eq
  · rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    have hne : i ≠ (σ ^ a) j := fun r => h ((show σ.SameCycle j i from ⟨a, by simp [r]⟩).symm)
    simp [w,e,hne]
  · simpa [w, mul_comm] using hn

private lemma build (σ : Equiv.Perm E) (s : Finset E) :
    ∃ m : Matrix E E k, m.det ≠ 0 ∧
      (∀ j ∈ s, Compatible p σ j (fun i => m i j)) ∧
      (∀ j ∉ s, (fun i => m i j) = Pi.single j 1) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, by simp, by simp, fun j _ => ?_⟩
    funext i; rw [Matrix.one_apply, Pi.single_apply]
  | @insert j s hj ih =>
    obtain ⟨m,nd,yes,no⟩ := ih
    let l : (E → k) →ₗ[k] k :=
      { toFun := fun c => (m.updateCol j c).det
        map_add' := det_updateCol_add _ _
        map_smul' := det_updateCol_smul _ _ }
    obtain ⟨v,hv,h⟩ := replace p σ j l (by
      change (m.updateCol _ _).det ≠ 0
      rwa [← no j hj,updateCol_eq_self])
    refine ⟨m.updateCol j v,h,fun i hi => ?_,fun i hi => ?_⟩
    · by_cases hij : i = j
      · subst i; simpa
      · simp [hij] at hi
        simpa [updateCol_ne hij] using yes i hi
    · simp at hi
      simpa [updateCol_ne hi.1] using no i hi.2

/-- Frobenius-fixed columns forming a basis. Each column is supported on
its own orbit. Lift each residue entry by Teichmüller. -/
theorem exists_matrix (σ : Equiv.Perm E) :
    ∃ m : Matrix E E k,
      (∀ i j, m i j ^ p = m (σ i) j) ∧
      (∀ i j, ¬σ.SameCycle i j → m i j = 0) ∧
      IsUnit (m.map (WittVector.teichmuller p)) := by
  obtain ⟨m,nd,yes,-⟩ := build (k := k) p σ Finset.univ
  simp only [Finset.mem_univ, forall_true_left] at yes
  refine ⟨m, fun i j => (yes j).1 i, fun i j => (yes j).2 i, (isUnit_iff_isUnit_det _).2 ?_⟩
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff _ ≠ 0
  have h : WittVector.constantCoeff.mapMatrix (m.map (WittVector.teichmuller p)) = m := by
    ext; simp
  rwa [RingHom.map_det,h]

end OAI.NumberTheory.Langlands.LatticeModifications.Escape.FrobeniusBasis
