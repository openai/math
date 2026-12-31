module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Corner
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Band
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Trace spectra

Suppose the operator x admits spectral decomposition (see Readable).
If a multiset gives its moments under a faithful trace, that identifies
its spectrum; each spectral projector has trace the multiplicity in
that multiset. Here faithful includes positivity on nonzero projections.
See `IsTrace`, `of_power`, `proj_trace`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℂ A]

def Readable (x : A) : Prop :=
  ∃ s : Finset ℂ, ∀ f g : ℂ[X], (∀ z ∈ s, f.eval z = g.eval z) → aeval x f = aeval x g

structure TraceSpect (t : A →ₗ[ℂ] ℂ) (x : A) (s : Multiset ℂ) : Prop where
  trace_eval (f : ℂ[X]) : t (aeval x f) = (s.map (fun z => f.eval z)).sum
  agree (f g : ℂ[X]) : (∀ z ∈ s, f.eval z = g.eval z) → aeval x f = aeval x g

namespace TraceSpect

variable {t : A →ₗ[ℂ] ℂ} {x : A} {s : Multiset ℂ}

lemma of_power (ht : IsTrace t) (hx : Readable x)
    (h : ∀ n : ℕ, t (x ^ n) = (s.map (· ^ n)).sum) : TraceSpect t x s := by
  have tr (f : ℂ[X]) : t (aeval x f) = (s.map (fun z => f.eval z)).sum := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      simp only [map_add, hf, hg, eval_add, Multiset.sum_map_add]
    | monomial n c =>
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
        ← Algebra.smul_def, map_smul, smul_eq_mul, h, eval_mul, eval_C, eval_pow, eval_X,
        Multiset.sum_map_mul_left]
  obtain ⟨r, hr⟩ := hx
  let cut (z) : ℂ := if z ∈ s then 0 else 1
  let p := Lagrange.interpolate (r ∪ s.toFinset) id cut
  have ep (z) (hz : z ∈ r ∨ z ∈ s) : p.eval z = cut z :=
    Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn (by simpa)
  have zp : aeval x p = 0 := by
    apply ht.faithful
    · rw [← map_mul]
      apply hr
      intro z hz
      rw [eval_mul, ep z (.inl hz)]
      unfold cut
      split <;> simp
    · rw [tr]
      apply Multiset.sum_eq_zero
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact (ep z (.inr hz)).trans (ite_eq_left hz)
  refine ⟨tr, fun f g e => ?_⟩
  have : aeval x ((f - g) * p) = aeval x (f - g) := by
    apply hr
    intro z hz
    rw [eval_mul, ep z (.inl hz), eval_sub]
    unfold cut
    split
    · rw [e z ‹_›, sub_self, zero_mul]
    · rw [mul_one]
  rw [map_mul, map_sub, zp, mul_zero] at this
  exact sub_eq_zero.mp this.symm

lemma vanishes (h : TraceSpect t x s) (f : ℂ[X]) (hf : ∀ z ∈ s, f.eval z = 0) :
    aeval x f = 0 :=
  (h.agree f 0 fun z hz => (hf z hz).trans (eval_zero.symm)).trans (map_zero _)

def proj (x : A) (s : Multiset ℂ) (z : ℂ) : A :=
  aeval x (Lagrange.basis s.toFinset id z)

lemma basis_eval (y z : ℂ) (hz : z ∈ s) :
    eval z (Lagrange.basis s.toFinset id y) = if y = z then 1 else 0 := by
  split
  · subst y
    exact Lagrange.eval_basis_self Function.injective_id.injOn (by simpa)
  · exact Lagrange.eval_basis_of_ne (v := id) ‹y ≠ z› (Multiset.mem_toFinset.mpr hz)

lemma idem (h : TraceSpect t x s) (z) : proj x s z * proj x s z = proj x s z := by
  rw [proj, ← map_mul]
  apply h.agree
  intro y hy
  rw [eval_mul, basis_eval z y hy]
  split <;> simp

lemma proj_trace (h : TraceSpect t x s) (z) : t (proj x s z) = s.count z := by
  rw [proj, h.trace_eval, Multiset.map_congr rfl (fun y hy => basis_eval z y hy)]
  clear h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases e : z = a
    · simp [e, add_comm]
    · simp [e]

lemma sum_proj (h : TraceSpect t x s) (m : ℕ) :
    ∑ z ∈ s.toFinset, z ^ m • proj x s z = x ^ m := by
  simp_rw [proj, ← map_smul (aeval x), ← map_sum]
  rw [← show aeval x (X ^ m : ℂ[X]) = x ^ m by simp]
  apply h.agree
  intro y hy
  rw [eval_finsetSum, Finset.sum_eq_single y]
  · rw [eval_smul, basis_eval y y hy, ite_eq_left rfl, smul_eq_mul, mul_one, eval_pow, eval_X]
  · intro z _ hz
    rw [eval_smul, basis_eval z y hy, ite_eq_right hz, smul_zero]
  · simp [hy]

lemma high (b : Band ℂ) (h : TraceSpect t x b.letters) :
    b.Top 1 (x ^ ·) (proj x b.letters b.peak) := by
  have each (z) (hz : z ∈ b.letters.toFinset) :
      b.Top 1 (fun m => z ^ m • proj x b.letters z)
        (if z = b.peak then proj x b.letters z else 0) := by
    split
    · subst z
      simpa using (Band.Top.peak (b := b) (k := 1) (proj x b.letters b.peak))
    · exact .low (.single (by simpa using hz) ‹_›) _
  have := Band.Top.sum each
  simpa [h.sum_proj, b.mem] using this

end TraceSpect

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
