module

public import OAI.NumberTheory.Langlands.Param.FactorDefs
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Semisimple representatives and parameter induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Induction on dimension. -/
@[elab_as_elim]
theorem dim_induction {motive : Param G → Prop} (P : Param G)
    (h : ∀ Q : Param G, (∀ R : Param G, R.dim < Q.dim → motive R) → motive Q) :
    motive P :=
  (measure dim).wf.induction P h

theorem exists_split {P : Param G} (h : P ≠ 0) (hs : ¬ P.Simple) :
    ∃ A B : Param G, A.dim < P.dim ∧ B.dim < P.dim ∧ P = A + B := by
  have hd : 0 < P.rep.dim := P.dim_pos_iff.mpr h
  rw [Simple, P.rep.simple_iff, and_iff_right hd] at hs
  push Not at hs
  obtain ⟨S, hn, ht⟩ := hs
  refine ⟨(P.rep.sub S).toParam (P.isContinuous_rep.sub S),
    (P.rep.quot S).toParam (P.isContinuous_rep.quot S), ?_, ?_, ?_⟩
  · rw [FRep.dim_toParam]
    exact P.rep.dim_sub_lt ht
  · rw [FRep.dim_toParam]
    exact P.rep.dim_quot_lt hn
  · exact ext (P.char_rep.symm.trans (P.rep.ses_sub_quot S).char)

/-- Induction on simple summands. -/
@[elab_as_elim]
theorem simple_induction {motive : Param G → Prop} (P : Param G) (zero : motive 0)
    (simple : ∀ Q : Param G, Q.Simple → motive Q)
    (add : ∀ A B : Param G, motive A → motive B → motive (A + B)) : motive P := by
  induction P using dim_induction with
  | _ P ih =>
    by_cases h : P = 0
    · exact h ▸ zero
    by_cases hs : P.Simple
    · exact simple P hs
    obtain ⟨A, B, hA, hB, rfl⟩ := exists_split h hs
    exact add A B (ih A hA) (ih B hB)

theorem semisimple_rep (P : Param G) : P.rep.Semisimple := by
  induction P using simple_induction with
  | zero =>
    rw [((0 : Param G).rep.iso_zero_iff.mpr dim_zero).semisimple]
    exact FRep.semisimple_zero
  | simple Q hs => exact FRep.Simple.semisimple hs
  | add A B hA hB =>
    exact semisimple_rep_of_exists _ ⟨A.rep.prod B.rep,
      A.isContinuous_rep.prod B.isContinuous_rep, by simp, hA.prod hB⟩

variable {P : Param G}

theorem Simple.dim_pos (hs : P.Simple) : 0 < P.dim :=
  FRep.Simple.dim_pos hs

theorem Simple.ne_zero (hs : P.Simple) : P ≠ 0 :=
  P.dim_pos_iff.mp hs.dim_pos

@[simp] theorem not_simple_zero : ¬ (0 : Param G).Simple :=
  fun hs => hs.ne_zero rfl

theorem simple_of_dim_one (h : P.dim = 1) : P.Simple :=
  FRep.simple_of_dim_one h

@[simp] theorem simple_one : (1 : Param G).Simple :=
  simple_of_dim_one dim_one

@[simp] theorem simple_line (χ : G →ₜ* ℂ) : (line χ).Simple :=
  simple_of_dim_one (dim_line χ)

@[simp] theorem simple_lineUnit (χ : G →ₜ* ℂˣ) : (lineUnit χ).Simple :=
  simple_line _

/-! ### Existence of factorization -/

private theorem exists_factors (P : Param G) :
    ∃ m : Multiset (Param G), (∀ A ∈ m, A.Simple) ∧ (m.map id).sum = P := by
  induction P using simple_induction with
  | zero => exact ⟨0, by simp⟩
  | simple Q hs => exact ⟨{Q}, by simp [hs]⟩
  | add A B hA hB =>
    obtain ⟨m, hm, rfl⟩ := hA
    obtain ⟨n, hn, rfl⟩ := hB
    refine ⟨m + n, ?_, by simp⟩
    intro Q hQ
    exact (Multiset.mem_add.mp hQ).elim (hm Q) (hn Q)

theorem simple_of_mem_factors {A : Param G} (h : A ∈ P.factors) : A.Simple :=
  (decode_spec_of_exists (exists_factors P)).1 A h

@[simp] theorem sum_factors (P : Param G) : P.factors.sum = P := by
  simpa [factors] using (decode_spec_of_exists (exists_factors P)).2

theorem le_of_mem_factors {A : Param G} (h : A ∈ P.factors) : A ≤ P := by
  rw [← P.sum_factors]
  obtain ⟨n, e⟩ := Multiset.exists_cons_of_mem h
  rw [e, Multiset.sum_cons]
  exact le_self_add

@[simp] theorem factors_zero : (0 : Param G).factors = 0 := by
  by_contra hn
  obtain ⟨A, h⟩ := Multiset.exists_mem_of_ne_zero hn
  exact (simple_of_mem_factors h).ne_zero (le_zero_iff.mp (le_of_mem_factors h))

theorem factors_injective : Function.Injective (factors (G := G)) :=
  Function.LeftInverse.injective sum_factors

@[simp] theorem factors_eq_zero : P.factors = 0 ↔ P = 0 := by
  rw [← factors_zero, factors_injective.eq_iff]

theorem exists_simple_le (h : P ≠ 0) : ∃ A ≤ P, A.Simple := by
  obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero (mt factors_eq_zero.mp h)
  exact ⟨A, le_of_mem_factors hA, simple_of_mem_factors hA⟩

/-- Induction adding one simple parameter at a time. -/
@[elab_as_elim]
theorem simple_add_induction {motive : Param G → Prop} (P : Param G) (zero : motive 0)
    (add : ∀ A B : Param G, A.Simple → motive B → motive (A + B)) : motive P := by
  induction P using dim_induction with
  | _ P ih =>
    by_cases h : P = 0
    · exact h ▸ zero
    obtain ⟨A, ⟨B, rfl⟩, hs⟩ := exists_simple_le h
    exact add A B hs (ih B (by simpa using hs.dim_pos))

end OAI.NumberTheory.Langlands.Param
