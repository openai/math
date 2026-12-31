module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Edge

/-! Query cuts and section recursion by adding a vertex last. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

variable {t : VTape R G}

open Ctx
variable {x y : Ctx R.Bundle} {ι : Type}
variable {S : Finset ι} {p : ι → t.Seat x} {w : ι → ℝ}
variable {P : ι → ι → LProfile G} {A : ι → LProfile G}

def query (t : VTape R G) (S : Finset ι) (p : ι → t.Seat x)
    (P : ι → ι → LProfile G) (A : ι → LProfile G) : x.space.Cut :=
  t.sec S p P ⊓ t.tests S p A

lemma insert_query (e : x.Emb y) :
    e.insertA (fun B => B) (t.query S p P A) =
      t.query S (fun i => (p i).map e) P A := by
  rw [query, Emb.insertA_inf, insert_sec, insert_tests, query]

lemma query_congr {q : ι → t.Seat x} (hp : ∀ i ∈ S, p i = q i)
    {Q : ι → ι → LProfile G} (hP : ∀ i ∈ S, ∀ j ∈ S, P i j = Q i j)
    {B : ι → LProfile G} (hA : ∀ i ∈ S, A i = B i) :
    t.query S p P A = t.query S q Q B := by
  rw [query, sec_congr hp hP, tests_congr hp hA, query]

lemma query_le_sec : t.query S p P A ≤ t.sec S p P := inf_le_left

lemma query_le_tests : t.query S p P A ≤ t.tests S p A := inf_le_right

lemma SymEdges.mono {S' : Finset ι} (h : SymEdges S P) (hs : S' ⊆ S) :
    SymEdges S' P where
  rev i hi j hj := h.rev i (hs hi) j (hs hj)
  diag i hi := h.diag i (hs hi)

lemma SymEdges.of_insert [DecidableEq ι] {i : ι} (h : SymEdges (insert i S) P) :
    SymEdges S P := h.mono (Finset.subset_insert ..)

namespace Valid

variable (h : t.Valid)
include h

lemma neutral_leaf {u : ℝ} (hu : 0 ≤ u) : (t.leaf u).Neutral := fun _ => h.neutral hu

lemma neutral_whole (hp : t.Whole S p w) : x.Neutral := by
  intro j
  obtain ⟨i, hi, he⟩ := hp.onto j
  obtain ⟨hw, e, eq⟩ := hp.at_eq i hi
  rw [eq] at he
  rw [← Option.some.inj he, e.lab]
  exact h.neutral hw

lemma tests_antitone {B : ι → LProfile G} (hle : ∀ i ∈ S, B i ≤ A i) :
    t.tests S p A ≤ t.tests S p B :=
  le_tests.mpr fun i hi => (tests_le hi).trans (h.test_anti _ (hle i hi))

lemma sec_antitone {Q : ι → ι → LProfile G} (hle : ∀ i ∈ S, ∀ j ∈ S, Q i j ≤ P i j) :
    t.sec S p P ≤ t.sec S p Q :=
  le_sec.mpr fun i hi j hj => (sec_le hi hj).trans (h.edge_anti _ _ (hle i hi j hj))

lemma tests_top (hA : ∀ i ∈ S, A i = 0) : t.tests S p A = ⊤ := by
  refine top_unique (le_tests.mpr fun i hi => ?_)
  rw [hA i hi, h.test_zero]

lemma sec_top (hp : ∀ i ∈ S, ∀ j ∈ S, P i j = 0) : t.sec S p P = ⊤ := by
  refine top_unique (le_sec.mpr fun i hi j hj => ?_)
  rw [hp i hi j hj, h.edge_zero]

lemma tests_sup (B : ι → LProfile G) :
    t.tests S p (A ⊔ B) = t.tests S p A ⊓ t.tests S p B := by
  simp [tests, h.test_sup, Finset.inf_eq_iInf, iInf_inf_eq]

lemma sec_sup (Q : ι → ι → LProfile G) :
    t.sec S p (P ⊔ Q) = t.sec S p P ⊓ t.sec S p Q := by
  simp [sec, h.edge_sup, Finset.inf_eq_iInf, iInf_inf_eq]

section
variable (hx : x.Neutral)
include hx

lemma core_tests : t.s.Core x.space (t.tests S p A) :=
  h.core_finset_inf hx.space (fun i _ => h.core_test (p i) (A i) hx)

lemma clear_sec : x.space.Clear (t.sec S p P) :=
  h.clear_finset_inf hx.space (fun i _ => h.clear_finset_inf hx.space
    (fun j _ => h.clear_edge (p i) (p j) (P i j) hx))

lemma core_sec : t.s.Core x.space (t.sec S p P) :=
  h.act.core_clear hx.space (h.clear_sec hx)

lemma core_query : t.s.Core x.space (t.query S p P A) :=
  h.act.core_inf (h.core_sec hx) (h.core_tests hx)

lemma act_tests (z : TimeGroup G) :
    t.s.act x.space z (t.tests S p A) = t.tests S p (fun i => (A i).right z) := by
  rw [tests, h.act_finset_inf hx.space (fun i _ => h.core_test (p i) (A i) hx)]
  simp only [tests, h.act_test _ _ hx]

lemma act_query (z : TimeGroup G) :
    t.s.act x.space z (t.query S p P A) = t.query S p P (fun i => (A i).right z) := by
  rw [query, h.act.act_inf (h.core_sec hx) (h.core_tests hx),
    h.act.act_clear hx.space (h.clear_sec hx), h.act_tests hx, query]
end

variable [DecidableEq ι] {i : ι} {u : ℝ}

lemma sec_insert (hp : SymEdges (insert i S) P) :
    t.sec (insert i S) p P = t.sec S p P ⊓
      (S.inf fun j => t.edge (p i) (p j) (P i j)) := by
  have he (j : ι) (hj : j ∈ S) :
      t.edge (p j) (p i) (P j i) = t.edge (p i) (p j) (P i j) := by
    rw [h.edge_rev, hp.rev j (by simp [hj]) i (by simp)]
  simp only [sec, Finset.inf_insert, edge_self, top_inf_eq]
  simp only [Finset.inf_eq_iInf, iInf_inf_eq]
  rw [iInf_congr (fun j => iInf_congr (he j)), ← inf_assoc, inf_idem, inf_comm]

lemma sec_snoc (hx : x.Neutral) (hi : i ∉ S) (hu : 0 ≤ u)
    (hp : SymEdges (insert i S) P) :
    t.sec (insert i S) (t.snoc p i hu) P =
      t.k.sections t.s u x.space (t.query S p P (P i)) := by
  rw [h.sec_insert hp, query,
    h.sect.sections_inf hu (h.core_sec hx) (h.core_tests hx),
    h.sect.sections_clear hu hx.space (h.clear_sec hx)]
  congr 1
  · calc
      _ = (Emb.inl x (t.leaf u)).insertA (fun B => B) (t.sec S p P) := by
        rw [insert_sec]
        exact sec_congr (fun j hj => snoc_mem hi hj hu) (fun _ _ _ _ => rfl)
      _ = _ := Emb.insertA_inl ..
  · rw [tests, h.sections_finset_inf hx.space (fun j _ => h.core_test (p j) (P i j) hx) hu]
    refine Finset.inf_congr rfl fun j hj => ?_
    rw [snoc_same, snoc_mem hi hj, h.sections_test _ _ hx hu]

end Valid

lemma tests_insert [DecidableEq ι] (i : ι) :
    t.tests (insert i S) p A = t.test (p i) (A i) ⊓ t.tests S p A :=
  Finset.inf_insert

lemma tests_snoc [DecidableEq ι] {i : ι} (hi : i ∉ S) {u : ℝ} (hu : 0 ≤ u) :
    t.tests (insert i S) (t.snoc p i hu) A =
      (tLeft x.space.gen).sub (t.kernel u (A i)) ⊓ (tRight _).sub (t.tests S p A) := by
  rw [tests_insert, snoc_same, test_last]
  rw [← Emb.insertA_inl (y := t.leaf u) (fun B => B), insert_tests]
  exact congrArg _ (tests_congr (fun j hj => snoc_mem hi hj hu) (fun _ _ => rfl))

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
