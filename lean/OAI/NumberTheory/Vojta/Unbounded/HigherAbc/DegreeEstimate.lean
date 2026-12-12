module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ExceptionalDegree
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.CoordinateIndices
import Mathlib.Tactic.FieldSimp

/-!
## Effective-degree version in the absolute case

Proof at lines 686–697. The coefficient error is requested
here on a sequence `1/N`; we invoke the forms theorem at a computable
precision along that sequence, so we inherit computable bounds for
degrees. This implication is used in Theorem C.
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith Gauge LinearForms HigherAbc

/-- By omitting a largest entry locally, we omit a zero λ at each
place; for these choices, the total is the sum of heights over all
indices. -/
private lemma exists_best {K : Type} [Field K] [NumberField K]
    {m : ℕ} (a : Fin (m + 1) → K) :
    ∃ sel : Place K → Fin (m + 1),
      mean (fun v => ∑ i, lam a v (skip (sel v) i)) =
        Fintype.card (Fin (m + 1)) * projectiveHeight a := by
  choose sel hs using fun v : Place K => v.exists_eq_abvMax (Set.finite_range a)
  refine ⟨sel, (congrArg mean (funext ?_)).trans (hasMean_sum_lam a).eq⟩
  intro v
  have van : lam a v (sel v) = 0 := sub_eq_zero.mpr (congrArg Real.log (hs v).symm)
  rw [← sum_skip (lam a v) (sel v), van, add_zero]

@[expose] public def HigherAbc.prec (n N : ℕ) : ℕ :=
  100 * n ^ 2 * (n + 1) * (N + 1)

variable {n : ℕ}

private lemma prec_ok (hn : 2 ≤ n) (N : ℕ) : 10 * n ≤ HigherAbc.prec n N := by
  unfold HigherAbc.prec
  have h : 1 ≤ n := by omega
  calc
    10 * n ≤ 100 * (n * n) := Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right n h)
    _ ≤ _ := by
      rw [sq]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

private lemma absorb (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) {h r C b : ℝ}
    (ineq : Fintype.card (Fin (n + 1)) * h ≤
      factor (Fin n) (Fin (n + 1)) (HigherAbc.prec n N) * h + r + C * b) :
    h ≤ (1 + 1 / (N : ℝ)) * r + ((1 + 1 / (N : ℝ)) * C) * b := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have Npos : 0 < (N : ℝ) := by exact_mod_cast hN
  let w := 1 + 1 / (N : ℝ)
  let f := factor (Fin n) (Fin (n + 1)) (HigherAbc.prec n N)
  have eq : w * ((Fintype.card (Fin (n + 1)) : ℝ) - f) = 1 := by
    simp only [w, f, factor, HigherAbc.prec, Fintype.card_fin]
    push_cast
    field_simp
    ring
  calc
    h = w * (((Fintype.card (Fin (n + 1)) : ℝ) - f) * h) := by rw [← mul_assoc, eq, one_mul]
    _ ≤ w * (r + C * b) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
      rw [sub_mul, sub_le_iff_le_add']
      simpa only [f, ← add_assoc] using ineq
    _ = _ := by unfold w; ring

variable {d : ℕ → ℕ → ℕ → ℕ}

public theorem computableExceptionalDegree_of_forms (forms : LinearForms.UniformFormsBound d) (hn : 2 ≤ n) :
    ComputableExceptionalDegree n (fun N => d n (n + 1) (HigherAbc.prec n N)) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  choose M hM using HigherAbc.transition (n := n)
  have hf := forms (Fin n) (Fin (n + 1))
  rw [Fintype.card_fin, Fintype.card_fin] at hf
  obtain ⟨dc, de⟩ := hf
  constructor
  · exact dc.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.succ).to_comp
  intro N hN
  obtain ⟨P, hP, hom, bound⟩ :=
    de (Fin (n + 1)) skip (Fin.last n) M (HigherAbc.prec n N) (by simpa using prec_ok hn N)
  refine ⟨P, hP, by rw [hom.totalDegree hP]; exact hom, hom.totalDegree_le, ?_⟩
  intro u hu
  obtain ⟨C, hyp⟩ := bound u hu
  refine ⟨(1 + 1 / (N : ℝ)) * C, ?_⟩
  intro E _ _ a sum0 nz ok
  rw [skip_last] at hyp
  obtain ⟨sel, best⟩ := exists_best a
  have ineq := hyp E a ok nz (fun k => hM k E a sum0) sel
  rw [best] at ineq
  rw [tupleHeight_eq]
  exact absorb hn hN ineq

public theorem computableFourTermDegree_of_forms (forms : LinearForms.UniformFormsBound d) : ComputableFourTermDegree :=
  ⟨_, computableExceptionalDegree_of_forms forms (by decide)⟩

end OAI.NumberTheory.Vojta.Unbounded
