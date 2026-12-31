module

public import OAI.NumberTheory.Langlands.FRep.FRepDensity
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Trace-one corner collapse

In the operator algebra on the distinct-simple support with positive weights:
given an idempotent p of weighted trace one, suppose that for every two group
elements, the product in the p corner of their projections there is nilpotent
or trace-times-identity (with this weighted trace). Then this corner must be
one-dimensional, and there's a support element of weight exactly one.

We will get the hypothesis by a Cayley–Hamilton peeling argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Module

section abstract

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Properties of a weighted trace. -/
structure IsTrace (t : A →ₗ[ℂ] ℂ) : Prop where
  cycle (x y) : t (x * y) = t (y * x)
  nil {x} : IsNilpotent x → t x = 0
  pos {x} : x * x = x → x ≠ 0 → 0 < (t x).re
  separates {x} : (∀ y, t (x * y) = 0) → x = 0

namespace IsTrace

variable {t : A →ₗ[ℂ] ℂ} (h : IsTrace t) {p : A} (pp : p * p = p)

include h

lemma faithful {x} (hx : x * x = x) (e : t x = 0) : x = 0 := by
  by_contra ne
  simpa [e] using h.pos hx ne

include pp

theorem corner (S : Set A) (span : Submodule.span ℂ S = ⊤) (one : 1 ∈ S)
    (rel : ∀ x ∈ S, ∀ y ∈ S,
      let b := p * x * p * y * p
      IsNilpotent b ∨ b = t b • p)
    (z : A) : p * z * p = t (p * z * p) • p := by
  have ind (u : A) : u ∈ Submodule.span ℂ S := by rw [span]; trivial
  induction ind z using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ih ih' => rw [mul_add, add_mul, map_add, add_smul, ← ih, ← ih']
  | smul _ _ _ ih => rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_smul, ← ih]
  | mem u hu =>
    let x := p * u * p
    have l : p * x = x := by unfold x; rw [← mul_assoc, ← mul_assoc, pp]
    have r : x * p = x := by unfold x; rw [mul_assoc, pp]
    have rx (y) (hy : y ∈ S) :
        IsNilpotent (x * y * p) ∨ x * y * p = t (x * y * p) • p := rel u hu y hy
    have e := rx 1 one
    rw [mul_one, r] at e
    rcases e with nil | done
    case inr => exact done
    change x = t x • p
    rw [h.nil nil, zero_smul]
    apply h.separates
    intro y
    induction ind y using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ih ih' => rw [mul_add, map_add, ih, ih', add_zero]
    | smul _ _ _ ih => rw [mul_smul_comm, map_smul, ih, smul_zero]
    | mem y hy =>
      rw [← show t (x * y * p) = t (x * y) by rw [h.cycle, ← mul_assoc, l]]
      by_contra ne
      have e := (rx y hy).resolve_left fun w => ne (h.nil w)
      -- Thus x right-invertible in the corner. But nilpotent.
      have lower (k : ℕ) (hk : x ^ (k + 1) = 0) : x = 0 := by
        induction k with
        | zero => simpa using hk
        | succ k ih =>
          apply ih
          suffices t (x * y * p) • x ^ (k + 1) = 0 from (smul_eq_zero.mp this).resolve_left ne
          rw [show x ^ (k + 1) = x ^ (k + 1) * p by rw [pow_succ, mul_assoc, r]]
          rw [← mul_smul_comm, ← e, ← mul_assoc, ← mul_assoc, ← pow_succ, hk, zero_mul, zero_mul]
      obtain ⟨k, hk⟩ := nil
      simp [lower k (by rw [pow_succ, hk, zero_mul])] at ne

end IsTrace
end abstract

variable {G I : Type*} [Group G] [Fintype I] (R : I → FRep ℂ G) (w : I → ℝ)

/-- Algebra of operators of the support. -/
abbrev Pack := ∀ i, End ℂ (R i)

def tw : Pack R →ₗ[ℂ] ℂ where
  toFun x := ∑ i, w i * LinearMap.trace ℂ _ (x i)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

lemma tester (x : Pack R) (hx : x ≠ 0) :
    ∃ (i : I) (y : Pack R) (v : R i),
      x i v ≠ 0 ∧ y i (x i v) = v ∧ tw R w (x * y) = w i := by
  classical
  obtain ⟨i, v, hv⟩ : ∃ i v, x i v ≠ 0 := by
    by_contra! h
    exact hx (funext fun i => LinearMap.ext (h i))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  refine ⟨i, Pi.single i (f.smulRight v), v, hv, by simp [hf], ?_⟩
  change ∑ j, _ = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.mul_apply, Pi.single_eq_same]
    rw [show x i * f.smulRight v = f.smulRight (x i v) from
      LinearMap.ext (fun u => (x i).map_smul _ _), LinearMap.trace_smulRight, hf, mul_one]
  · intro j _ hj
    rw [Pi.mul_apply, Pi.single_eq_of_ne hj, mul_zero, map_zero, mul_zero]
  · simp

lemma tw_isTrace (hw : ∀ i, 0 < w i) : IsTrace (tw R w) where
  cycle x y := by
    change ∑ i, _ = ∑ i, _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Pi.mul_apply, LinearMap.trace_mul_comm]
  nil {x} hx := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨k, hk⟩ := hx
    have hi : IsNilpotent (x i) :=
      ⟨k, by rw [← Pi.pow_apply, hk, Pi.zero_apply]⟩
    rw [(LinearMap.isNilpotent_trace_of_isNilpotent hi).eq_zero, mul_zero]
  pos {x} hx ne := by
    have hi (i) : IsIdempotentElem (x i) := congrFun hx i
    let a i := finrank ℂ (x i).range
    have tr i : LinearMap.trace ℂ _ (x i) = a i :=
      (LinearMap.IsIdempotentElem.isProj_range _ (hi i)).trace
    change 0 < Complex.re (∑ i, _)
    simp only [tr, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.natCast_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp ne
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hw i) (Nat.cast_pos.mpr ?_)⟩
    apply Nat.pos_of_ne_zero
    intro z
    apply hi'
    apply (LinearMap.IsIdempotentElem.trace_eq_zero_iff (hi i)).mp
    rw [tr, z, Nat.cast_zero]
  separates {x} h := by
    by_contra ne
    obtain ⟨i, y, _, -, -, e⟩ := tester R w x ne
    rw [h] at e
    exact (hw i).ne' (by exact_mod_cast e.symm)

def allRep : G →* Pack R where
  toFun g i := (R i).ρ g
  map_one' := funext fun i => map_one (R i).ρ
  map_mul' x y := funext fun i => map_mul (R i).ρ x y

theorem corner_one
    (hs : ∀ i, (R i).Simple) (hd : Pairwise fun i j => ¬ (R i).Iso (R j))
    (hw : ∀ i, 0 < w i)
    {p : Pack R} (pp : p * p = p) (tp : tw R w p = 1)
    (rel : ∀ a b : G,
      let x := p * allRep R a * p * allRep R b * p
      IsNilpotent x ∨ x = tw R w x • p) :
    ∃ i, w i = 1 := by
  obtain ⟨i, y, v, hv, hy, e⟩ := tester R w p (by rintro rfl; simp at tp)
  have h := tw_isTrace R w hw
  have eqn := h.corner pp (Set.range (allRep R)) (FRep.span_range_simple R hs hd)
    ⟨1, map_one _⟩ (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact rel a b) y
  rw [h.cycle, ← mul_assoc p p, pp, e] at eqn
  have : p i (y i (p i v)) = (w i : ℂ) • p i v :=
    LinearMap.congr_fun (congrFun eqn i) v
  rw [hy] at this
  have wi : (w i : ℂ) = 1 := by
    apply smul_left_injective ℂ hv
    exact this.symm.trans (one_smul ℂ _).symm
  exact ⟨i, by exact_mod_cast wi⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
