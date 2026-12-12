module

public import OAI.NumberTheory.Transcendence.Eff.DNF
public import OAI.NumberTheory.Transcendence.Eff.QETools
import OAI.NumberTheory.Transcendence.Eff.Determinism

/-!
# Real quantifier elimination

Finishes the proof of `EffQE`. Ordinary QE follows (see
`DNF.assemblyStepQE`). See `QETools` for the core algorithm, which
effectively solves sign queries for univariate polynomials.

We first eliminate one variable while working abstractly with
"descriptions" of predicates, a notion supporting positive sign tests
and propositional connectives. Then specialize to describing a predicate
by a DNF which is correct at a given valuation. By varying the valuation
and using determinism we get a DNF correct everywhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.RealQE
open Polynomial Set

/-! ## Changing variables -/

def unbounded (x : ℝ) : ℝ := x / (1 - x^2)

theorem surj_unbounded (y : ℝ) : ∃ x ∈ Ioo (-1 : ℝ) 1, unbounded x = y := by
  let f (x : ℝ) := x - y * (1 - x^2)
  have c : Continuous f := by unfold f; fun_prop
  have bounds : (-1 : ℝ) ≤ 1 := (neg_nonpos.mpr zero_le_one).trans zero_le_one
  have between : 0 ∈ Ioo (f (-1)) (f 1) := by simp [f]
  obtain ⟨x, hx, e⟩ := intermediate_value_Ioo bounds c.continuousOn between
  exact ⟨x, hx, (div_eq_iff (denom_pos hx).ne').mpr (sub_eq_zero.mp e)⟩

/-- For variable type V plus one variable, and given values of the V
variables, substitute y := x/(1−x²) for y to get a univariate polynomial
fraction on (-1, 1), denominator positive. -/
theorem substitute :
    Can (ALL [ERep ℝ] (V : Type) [ERep V], ringOps ℝ ⟶ₑ
      INPUT (z : V → ℝ) (p : MvPolynomial (V ⊕ Unit) ℤ),
        FIND nd : ℝ[X] × ℝ[X],
          ∀ x ∈ Ioo (-1 : ℝ) 1,
            0 < nd.2.eval x ∧
            nd.1.eval x =
              p.eval₂ (Int.castRingHom ℝ) (Sum.elim z (fun _ => unbounded x)) * nd.2.eval x) := by
  eff_intro' V z
  eff_apply Mv.can_induction
  · eff_use (0, 1)
    · eff
    · simp
  · eff_intro a
    eff_use (C (a : ℝ), 1)
    · eff
    · intro x _; rw [MvPolynomial.eval₂_C]; simp
  · eff_intro p q ih jh
    eff_obtain u hu := ih
    eff_obtain v hv := jh
    eff_use (u.1 * v.2 + v.1 * u.2, u.2 * v.2)
    · eff
    · intro x hx
      simp only [eval_mul, eval_add, (hu x hx).2, (hv x hx).2, MvPolynomial.eval₂_add]
      exact ⟨mul_pos (hu x hx).1 (hv x hx).1, by ring⟩
  · eff_intro p i ih
    eff_obtain u hu := ih
    eff_destruct! i with [a] [_]
    · eff_use (u.1 * C (z a), u.2)
      · eff
      · intro x hx
        refine ⟨(hu x hx).1, ?_⟩
        simp [(hu x hx).2]
        ring
    · eff_use (u.1 * X, u.2 * (1 - X^2))
      · eff
      · intro x hx
        simp [(hu x hx).2]
        refine ⟨mul_pos (hu x hx).1 (denom_pos hx), ?_⟩
        rw [mul_mul_mul_comm _ (unbounded x)]
        rw [unbounded, div_mul_cancel₀ _ (denom_pos hx).ne']

theorem clause_to_constraints :
    Can (ALL [ERep ℝ] (V : Type) [ERep V], ringOps ℝ ⟶ₑ
      INPUT (z : V → ℝ) (c : DNF.Clause (V ⊕ Unit)),
        FIND sw : Constraints × Constraints,
          ∀ x ∈ Ioo (-1 : ℝ) 1,
            DNF.Sat c (Sum.elim z (fun _ => unbounded x)) ↔ strict sw.1 x ∧ weak sw.2 x) := by
  eff_intro' V z
  eff_list_induction i c ih
  · eff_use ([], [])
    · eff
    · simp [DNF.Sat, strict, weak]
  eff_obtain sw h := ih
  eff_obtain nd k := substitute V z i.1
  · eff
  · eff
  · eff
  have step (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      DNF.Sat (i :: c) (Sum.elim z (fun _ => unbounded x)) ↔
        ((i.2 = true ↔ 0 < nd.1.eval x) ∧ strict sw.1 x ∧ weak sw.2 x) := by
    rw [← h x hx, (k x hx).2, mul_pos_iff_of_pos_right (k x hx).1]
    exact List.forall_mem_cons
  eff_cases b : i.2 = true
  · eff
  · eff_use (nd.1 :: sw.1, sw.2)
    · eff
    · intro x hx
      rw [step x hx]
      simp [b, and_assoc]
  · eff_use (sw.1, -nd.1 :: sw.2)
    · eff
    · intro x hx
      rw [step x hx]
      simp [b, and_left_comm]

@[effect] theorem can_exists_clause :
    Can (SYMB D, ALL (V : Type) [ERep V],
      INPUT (z : V → ℝ) (c : DNF.Clause (V ⊕ Unit)),
        D.write (∃ y, DNF.Sat c (Sum.elim z (fun _ => y)))) := by
  eff_intro' D V z c
  eff_obtain sw h := clause_to_constraints V z c
  · eff
  · eff
  · eff
  describe Feasible sw.1 sw.2
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := surj_unbounded y
      exact ⟨x, hx, (h x hx).mp hy⟩
    · rintro ⟨x, hx, s, w⟩
      exact ⟨_, (h x hx).mpr ⟨s, w⟩⟩
  · eff

/-- Eliminate one variable, with abstract descriptions. -/
theorem can_exists_dnf :
    Can (SYMB D, ALL (V : Type) [ERep V],
      INPUT (z : V → ℝ) (f : DNF (V ⊕ Unit)),
        D.write (∃ y, f.eval (Sum.elim z (fun _ => y)))) := by
  eff_intro' D V z f
  describe ∃ c ∈ f, ∃ y, DNF.Sat c (Sum.elim z (fun _ => y))
  · simp only [DNF.eval_iff]
    exact ⟨fun ⟨y, c, h, s⟩ => ⟨c, h, y, s⟩, fun ⟨c, h, y, s⟩ => ⟨y, c, h, s⟩⟩
  · eff

theorem ringOps_image :
    Can (ALL (R : Type*) [Ring R] [ERep R] (S : Type*) [Ring S] (f : R →+* S),
      ringOps R ⟶ₑ (letI : ERep S := .image f; ringOps S)) := by
  eff_intro' R S f
  let : ERep S := .image f
  eff_split
  · eff_split
    · eff_split
      · eff_use 0
        · eff
        · exact map_zero _
      · eff_intro (x, h) (y, k)
        eff_obtain a ha := h
        eff_obtain b hb := k
        eff_use a+b
        · eff
        · rw [map_add, ha, hb]
    · eff_split
      · eff_use 1
        · eff
        · exact map_one _
      · eff_intro (x, h) (y, k)
        eff_obtain a ha := h
        eff_obtain b hb := k
        eff_use a*b
        · eff
        · rw [map_mul, ha, hb]
  · eff_intro (x, h)
    eff_obtain a ha := h
    eff_use -a
    · eff
    · rw [map_neg, ha]

/-! ## Specialize to symbolic expressions -/

theorem eliminate_pointwise :
    Can (ALL (V : Type) [ERep V],
      INPUT f : DNF (V ⊕ Unit), ALL z : V → ℝ,
        FIND g : DNF V, g.eval z ↔ ∃ y, f.eval (Sum.elim z (fun _ => y))) := by
  eff_intro' V f z
  -- Represent real numbers by polynomial expressions.
  let eval := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z
  let : ERep ℝ := .image eval
  let D : Descr := ⟨fun p => FIND g : DNF V, g.eval z ↔ p⟩
  eff_apply can_exists_dnf D V z f
  · -- Operations on descriptions.
    eff_split
    · eff_apply ringOps_image (MvPolynomial V ℤ) ℝ eval
      eff
    eff_split
    · eff_intro (x, h) (y, k)
      eff_obtain p hp := h
      eff_obtain q hq := k
      eff_use DNF.lit (q - p) true
      · eff
      · rw [← hp, ← hq]
        simp [eval]
    eff_split
    · eff_intro a b h k
      eff_obtain p hp := h
      eff_obtain q hq := k
      eff_use DNF.conj p q
      · eff
      · simp [hp, hq]
    · eff_intro a h
      eff_obtain p hp := h
      eff_use DNF.neg p
      · eff
      · simp [hp]
  · -- Names for the variables.
    eff_intro i
    eff_use MvPolynomial.X i
    · eff
    · simp [eval]
  · eff

/-- If variable equality is semidecidable, output names are unambiguous:
the output DNF doesn't depend on z. -/
theorem eliminate_semiEq :
    Can (ALL (V : Type) [ERep V], semiEqE V ⟶ₑ
      INPUT f : DNF (V ⊕ Unit),
        FIND g : DNF V, ∀ z, g.eval z ↔ ∃ y, f.eval (Sum.elim z (fun _ => y))) := by
  eff_intro' V f
  eff_apply find_forall
  · eff
  · eff_apply eliminate_pointwise V f
    eff

end OAI.NumberTheory.Transcendence.Effective.RealQE

namespace OAI.NumberTheory.Transcendence.Effective

/-- Real quantifier elimination. -/
theorem EffQE.assemblyStep : EffQE where
  elim := by
    eff_intro' V f
    -- Lift to finitely many variables.
    eff_obtain n v e he := DNF.can_finite_left V Unit f
    · eff
    eff_obtain g hg := RealQE.eliminate_semiEq (Fin n) e
    · eff
    · eff
    eff_use g.rename v
    · eff
    · intro x
      rw [DNF.eval_rename, hg, ← he]
      apply exists_congr
      intro y
      have : Sum.elim x (fun _ : Unit => y) ∘ Sum.map v id =
          Sum.elim (x ∘ v) (fun _ => y) := by ext i; cases i <;> rfl
      rw [DNF.eval_rename, this]

end OAI.NumberTheory.Transcendence.Effective
