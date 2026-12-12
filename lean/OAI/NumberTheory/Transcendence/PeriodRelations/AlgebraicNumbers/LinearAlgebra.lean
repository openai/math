module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.RingRules
public import OAI.LinearAlgebra.Matrix.GeneralizedInverse
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Finset

/-!
# Linear algebra over good fields

Uniform also in the field, using only GoodField operations as oracles.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polytime _root_.Matrix

open Lean Elab Tactic in
/-- Convenience syntax e.g. `pt_auto pt_obtain x hx := ...`: dispatch
`pt` on all generated subgoals *except* the last. -/
scoped elab "pt_auto " tac:tactic : tactic => focus do
  evalTactic tac
  let gs ← getUnsolvedGoals
  let mut rest := #[]
  for g in gs.dropLast do
    unless ← g.isAssigned do
      setGoals [g]
      evalTactic (← `(tactic| pt))
      rest := rest ++ (← getUnsolvedGoals).toArray
  setGoals (rest.toList ++ gs.getLast?.toList)

/-- Quantify over index types with Fintype, representation,
enumeration, equality. -/
scoped macro "ALLP_IDX " m:ident ", " A:term : term =>
  `(ALLP ($m:ident : Type*) [PRep $m] [Fintype $m], EnumP $m ⟶ₚ EqP $m ⟶ₚ $A)

/-- Quantify over represented types with enumeration and equality. -/
scoped macro "ALLP_TAB " m:ident ", " A:term : term =>
  `(ALLP ($m:ident : Type*) [PRep $m], EnumP $m ⟶ₚ EqP $m ⟶ₚ $A)

/-! ## Matrix multiplication -/

local macro "dotOver " K:ident ", " A:term : term =>
  `(ALLP ($K:ident : Type*) [NonUnitalNonAssocSemiring $K] [PRep $K],
    (INPUTP x y : $K, Get (x*y)) ⟶ₚ (INPUTP l : List $K, Get l.sum) ⟶ₚ $A)

@[pt_rule]
theorem dotProductPT : CanPT (dotOver K, ALLP_IDX n, INPUTP x y : n → K,
    Get (x ⬝ᵥ y)) := by
  unfold dotProduct
  pt

@[pt_rule]
theorem mulVecPT : CanPT (dotOver K, ALLP_TAB m, ALLP_IDX n,
    INPUTP (A : Matrix m n K) (x : n → K), Get (A *ᵥ x)) := by
  unfold mulVec
  pt

@[pt_rule]
theorem vecMulPT : CanPT (dotOver K, ALLP_IDX m, ALLP_TAB n,
    INPUTP (x : m → K) (A : Matrix m n K), Get (x ᵥ* A)) := by
  unfold vecMul
  pt

@[pt_rule]
theorem matrix_mul : CanPT (dotOver K, ALLP_TAB m, ALLP_IDX n, ALLP_TAB o,
    INPUTP (A : Matrix m n K) (B : Matrix n o K), Get (A * B)) := by
  pt_intro K _ _ _ _ m _ _ _ n _ _ _ _ o _ _ _ A B
  pt_change Get (of fun i j => A i ⬝ᵥ (fun k => B k j))
  pt

@[pt_rule]
theorem matrix_trace : CanPT (ALLP (K : Type*) [AddCommMonoid K] [PRep K],
    (INPUTP l : List K, Get l.sum) ⟶ₚ ALLP_IDX n,
    INPUTP A : Matrix n n K, Get A.trace) := by
  unfold trace
  pt

/-! ## Find a skeleton -/

scoped macro "ALLP_GF " K:ident ", " A:term : term =>
  `(ALLP ($K:ident : Type*) [Field $K] [PRep $K], GoodField $K ⟶ₚ $A)

open OAI.LinearAlgebra.Matrix.ColumnSelection

private theorem activePT : CanPT (ALLP_GF K, INPUTP (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) (t : ℕ),
    FINDP e, Active A t e) := by
  pt_intro K _ _ _ m n A t
  pt_apply loopPT t (fun k => FINDP e, Active A k e)
  · pt
  · pt_use (fun _ => none)
    · pt
    · exact start A
  · pt_intro i _ h
    pt_obtain e he := h
    let p (b : Fin m × Fin n) := e b.1 = none ∧
      (square A (Function.update e b.1 (some b.2))).det ≠ 0
    pt_have : INPUTP b, Get (p b)
    · unfold p square
      pt
    pt_cases hp : ∃ b, p b
    · pt
    · pt_obtain b hb := enumSearch _ p hp
      · pt
      · pt
      pt_use Function.update e b.1 (some b.2)
      · pt
      · exact he.step _ _ hb.1 hb.2
    · pt_use e
      · pt
      · exact ⟨he.1, .inl fun i hi j => of_not_not fun hn => hp ⟨(i,j),hi,hn⟩⟩
  · pt [short_option]

private theorem skeletonFinPT : CanPT (ALLP_GF K, INPUTP (m n : ℕ) (A : Matrix (Fin m) (Fin n) K),
    FINDP p : Finset (Fin n) × Matrix (Fin n) (Fin m) K, OAI.LinearAlgebra.Matrix.IsColumnSkeleton A p.1 p.2) := by
  pt_intro K _ _ _ m n A
  pt_auto pt_obtain e he := activePT K m n A (Fintype.card (Fin m) + 1)
  pt_use (selected e, pick e * (square A e)⁻¹)
  · unfold selected pick square
    pt
  · exact he.done.skeleton he.1

theorem skeletonPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n K,
    FINDP p : Finset n × Matrix n m K, OAI.LinearAlgebra.Matrix.IsColumnSkeleton A p.1 p.2) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ A
  pt_auto pt_obtain a e := enum_equiv m
  pt_auto pt_obtain b f := enum_equiv n
  pt_auto pt_obtain p hp := skeletonFinPT K a b (A.submatrix e.symm f.symm)
  pt_use (p.1.map f.symm.toEmbedding, p.2.submatrix f e)
  · pt_have : INPUTP x, Get (f.symm.toEmbedding x)
    · pt_intro x
      pt_change Get (f.symm x)
      pt
    pt
  · simpa [submatrix_submatrix] using hp.reindex e f

/-! ## Linear systems -/

theorem solvePT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (A : Matrix m n K) (b : m → K),
    ALLP _ : ∃ x, A *ᵥ x = b, FINDP x, A *ᵥ x = b) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ A b hb
  pt_auto pt_obtain p hp := skeletonPT K m n A
  pt_use p.2 *ᵥ b
  · pt
  · exact (hp.solve_iff b).mp hb

@[pt_rule]
theorem solvablePT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (A : Matrix m n K) (b : m → K), Get (∃ x, A *ᵥ x = b)) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ A b
  pt_auto pt_obtain p hp := skeletonPT K m n A
  rw [hp.solve_iff]
  pt

@[pt_rule]
theorem rankPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n K, Get A.rank) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ A
  pt_auto pt_obtain p hp := skeletonPT K m n A
  rw [hp.rank]; pt

@[pt_rule]
theorem liPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n, INPUTP v : n → m → K,
    Get (LinearIndependent K v)) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ v
  pt_via (Fintype.card n = (of v)ᵀ.rank)
  · pt
  · rw [linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols]; rfl

theorem selectPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n, INPUTP v : n → m → K,
    FINDP s : Finset n,
      LinearIndependent K (fun i : s => v i) ∧
      Submodule.span K (Set.range (fun i : s => v i)) = Submodule.span K (Set.range v)) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ v
  pt_auto pt_obtain p hp := skeletonPT K m n (of v)ᵀ
  pt_use p.1
  · pt
  · exact ⟨hp.linearIndependent_cols,hp.span⟩

@[pt_rule]
theorem memSpanPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (v : n → m → K) (x : m → K),
    Get (x ∈ Submodule.span K (Set.range v))) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ v x
  pt_via (∃ c, (of v)ᵀ *ᵥ c = x)
  · pt
  · change (x ∈ LinearMap.range (of v)ᵀ.mulVecLin) = _
    rw [range_mulVecLin]; rfl

theorem combinationPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP (v : n → m → K) (x : m → K),
    ALLP _ : x ∈ Submodule.span K (Set.range v),
    FINDP c : n → K, ∑ i, c i • v i = x) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ v x hx
  have hm : x ∈ LinearMap.range (of v)ᵀ.mulVecLin := by rw [range_mulVecLin]; exact hx
  pt_auto pt_obtain c hc := solvePT K m n (of v)ᵀ x hm
  pt_use c
  · pt
  · rw [mulVec_transpose, vecMul_eq_sum] at hc
    exact hc

theorem kernelPT : CanPT (ALLP_GF K, ALLP_IDX m, ALLP_IDX n,
    INPUTP A : Matrix m n K,
    FINDP p : (Σ t : ℕ, Fin t → n → K),
      LinearIndependent K p.2 ∧
      Submodule.span K (Set.range p.2) = LinearMap.ker A.mulVecLin) := by
  pt_intro K _ _ _ m _ _ _ _ n _ _ _ _ A
  classical
  pt_auto pt_obtain p hp := skeletonPT K m n A
  pt_have : Get p.1ᶜ
  · pt_change Get (Finset.univ \ p.1)
    pt
  pt_auto pt_obtain t e := enum_equiv ↥(p.1ᶜ : Finset n)
  pt_use ⟨t, fun j => (1-p.2*A).col (e.symm j)⟩
  · pt
  · refine ⟨hp.kernel.1.comp _ e.symm.injective, ?_⟩
    change Submodule.span K (Set.range
      ((fun j : ↥(p.1ᶜ : Finset n) => (1-p.2*A).col j) ∘ e.symm)) = _
    rw [e.symm.surjective.range_comp]
    exact hp.kernel.2

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
