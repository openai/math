module

public import OAI.NumberTheory.Langlands.OC.Mat
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Probe transfer

Probes are row-submodule tests for the ordinary matrix realization.
They promote *uniform pointwise* implications between intersections of
kernels. In particular they let us use ideal membership over fields (at
the generic fiber) or over local integer rings including depth-error
relations (at finite-place reductions).

The probe filter at a cut U consists of *all* row submodules containing
rows from an applicable finite list of tests. This is to transfer positive
implications, not negated ones.

The lattice structure is abstract here: we want to use exactly the same
calculation in generic and local categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter

variable {s : Scale} {R : Type} [CommRing R]
variable {X Y Z : Space s}

/-- The row module used by a probe at index i. -/
structure Probe (X : Space s) (R : Type) [CommRing R] where
  i : s.ι
  T : Submodule R (X.basis i → R)

def Probe.holds (p : Probe X R) (M : Mat X Y R) : Prop := ∀ j, M p.i j ∈ p.T

lemma Probe.holds_id (p : Probe X R) : p.holds (Mat.id X) ↔ p.T = ⊤ := by
  classical
  unfold Probe.holds
  rw [Mat.id_apply]
  constructor
  · intro h
    apply top_unique
    intro x _
    let I : Matrix (X.basis p.i) (X.basis p.i) R := 1
    have : x = ∑ j, x j • I j := by
      ext
      simp [I, Matrix.one_apply]
    rw [this]
    exact p.T.sum_mem fun _ _ => p.T.smul_mem _ (h _)
  · intro h j
    rw [h]
    trivial

def stack (M : Mat X Y R) (N : Mat X Z R) : Mat X (Y.bip Z) R :=
  fun i => .of (Sum.elim (M i) (N i))

lemma Probe.holds_stack (p : Probe X R) (M : Mat X Y R) (N : Mat X Z R) :
    p.holds (stack M N) ↔ p.holds M ∧ p.holds N := by
  refine ⟨fun h => ⟨fun j => h (.inl j), fun j => h (.inr j)⟩, ?_⟩
  rintro ⟨h, k⟩ (j | j)
  · exact h j
  · exact k j

/-- Probe filter package. -/
structure Lab (X : Space s) (R : Type) [CommRing R] (L : Type) [Preorder L] [Bot L] where
  field : L → Filter (Probe X R)
  fst (U : L) : Tendsto Probe.i (field U) s.U
  bottom (U : L) : U ≤ ⊥ ↔ ∀ᶠ p in field U, p.T = ⊤

variable {L : Type}

section
variable [Preorder L] [Bot L] (P : Lab X R L)

/-- The cut K is the kernel of M in this matrix language. -/
def Lab.Reflects (M : Mat X Y R) (K : L) : Prop :=
  ∀ U, U ≤ K ↔ ∀ᶠ p in P.field U, p.holds M

lemma Lab.Reflects.congr {P : Lab X R L} {M N : Mat X Y R} {K : L}
    (h : P.Reflects M K) (he : ∀ᶠ i in s.U, M i = N i) : P.Reflects N K := by
  intro U
  rw [h U]
  apply eventually_congr
  filter_upwards [(P.fst U).eventually he] with p hp
  simp only [Probe.holds, hp]

variable {L' : Type} [Preorder L'] [Bot L']

def Lab.transport (e : L' ≃o L) (he : e ⊥ = ⊥) : Lab X R L' where
  field U := P.field (e U)
  fst U := P.fst _
  bottom U := by rw [← P.bottom, ← he, e.le_iff_le]

lemma Lab.Reflects.transport {P : Lab X R L}
    {e : L' ≃o L} {he : e ⊥ = ⊥} {M : Mat X Y R} {K : L'}
    (h : P.Reflects M (e K)) : (P.transport e he).Reflects M K := by
  intro U
  exact e.le_iff_le.symm.trans (h (e U))

end

/-- Sufficient data: tests including identity and closed under stacking; a test whose
rows are eventually in the span of rows of a second test has larger kernel. -/
structure Tests (X : Space s) (R : Type) [CommRing R]
    (L : Type) [SemilatticeInf L] [BoundedOrder L] where
  valid {Y : Space s} : Mat X Y R → L → Prop
  id_ok : valid (Mat.id X) ⊥
  zero_ok : valid (0 : Mat X X R) ⊤
  stack_ok {Y Z : Space s} {M : Mat X Y R} {N : Mat X Z R} {U V : L} :
    valid M U → valid N V → valid (stack M N) (U ⊓ V)
  compare {Y Z : Space s} {M : Mat X Y R} {N : Mat X Z R} {U V : L} :
    valid M U → valid N V →
    (∀ᶠ i in s.U, ∀ j, N i j ∈ Submodule.span R (Set.range (M i).row)) →
    U ≤ V

namespace Tests

variable [SemilatticeInf L] [BoundedOrder L] (t : Tests X R L)

def fld (U : L) : Filter (Probe X R) where
  sets := {A | ∃ (Y : Space s) (M : Mat X Y R) (V : L), U ≤ V ∧ t.valid M V ∧
      ∀ᶠ i in s.U, ∀ T, (Probe.mk i T).holds M → ⟨i, T⟩ ∈ A}
  univ_sets := ⟨_, 0, ⊤, le_top, t.zero_ok, .of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨Y, M, V, h, hv, hm⟩ g
    refine ⟨Y, M, V, h, hv, ?_⟩
    filter_upwards [hm] with i hi T hT
    exact g (hi T hT)
  inter_sets := by
    rintro _ _ ⟨Y, M, V, h, hv, hm⟩ ⟨Z, N, W, g, gw, gn⟩
    refine ⟨_, stack M N, V ⊓ W, le_inf h g, t.stack_ok hv gw, ?_⟩
    filter_upwards [hm, gn] with i hi gi T hT
    rw [Probe.holds_stack] at hT
    exact ⟨hi T hT.1, gi T hT.2⟩

lemma holds_iff {N : Mat X Y R} {V : L} (hN : t.valid N V) (U : L) :
    (∀ᶠ p in t.fld U, p.holds N) ↔ U ≤ V := by
  constructor
  · rintro ⟨Z, M, W, h, hv, hm⟩
    apply h.trans (t.compare hv hN _)
    filter_upwards [hm] with i hi
    exact hi (Submodule.span R (Set.range (M i).row)) fun j =>
      Submodule.subset_span (Set.mem_range_self (f := (M i).row) j)
  · exact fun h => ⟨Y, N, V, h, hN, .of_forall fun _ _ => id⟩

def lab : Lab X R L where
  field := t.fld
  fst U := by
    intro A hA
    refine ⟨_, 0, ⊤, le_top, t.zero_ok, ?_⟩
    exact mem_of_superset hA fun _ h _ _ => h
  bottom U := by simpa only [Probe.holds_id] using (t.holds_iff t.id_ok U).symm

lemma reflects {N : Mat X Y R} {V : L} (h : t.valid N V) :
    t.lab.Reflects N V := fun U => (t.holds_iff h U).symm

end Tests

lemma factor_of_rows {M : Mat X Y R} {N : Mat X Z R}
    (h : ∀ᶠ i in s.U, ∀ j, N i j ∈ Submodule.span R (Set.range (M i).row)) :
    ∃ P : Mat Y Z R, ∀ᶠ i in s.U, N i = P i * M i := by
  have he : ∀ᶠ i in s.U, ∃ p : Matrix (Z.basis i) (Y.basis i) R, N i = p * M i := by
    filter_upwards [h] with i hi
    choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R).mp (hi j)
    refine ⟨Matrix.of c, ?_⟩
    ext j k
    rw [← hc, Finset.sum_apply]
    rfl
  classical
  refine ⟨fun i => Classical.epsilon (fun p => N i = p * M i), ?_⟩
  filter_upwards [he] with i hi
  exact Classical.epsilon_spec hi

lemma stack_rank_of_rows {K : Type} [Field K] {M : Mat X Y K} {N : Mat X Z K}
    (h : ∀ᶠ i in s.U, ∀ j, N i j ∈ Submodule.span K (Set.range (M i).row)) :
    ∀ᶠ i in s.U, (stack M N i).rank = (M i).rank := by
  filter_upwards [h] with i hi
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have he : Submodule.span K (Set.range (stack M N i).row) =
      Submodule.span K (Set.range (M i).row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j | j, rfl⟩
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact hi j
    · exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  rw [he]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
