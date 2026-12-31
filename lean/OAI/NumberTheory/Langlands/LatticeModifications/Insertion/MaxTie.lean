module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Maximal ties

Combinatorial induction of Paper 4 `force:ties`, with also a version
for multiple systems on the same strata used in place of normal cubes
in Contact pressure. We separate the induction from all geometric
proximity notions. The interface `Forest.Test` asks the user to specify
when a node is ready (proximity at a given depth) and to show that one
can pass to a node of strictly lower dimension if a certain valuation
is high. Then `Forest.Test.card_near` counts near-minimal colors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

/-- Depth hierarchy conditions. `V` indexes vertices, `I` strata. `K` measures
a multiplicative comparability bound (unused for a single vertex; take 1).
`ε` is the tie tolerance for this lemma (use smaller shifts in perturbations). -/
structure Hierarchy {V I : Type*} [LT I] (T : V → I → ℝ) (ε K : ℝ) : Prop where
  K_one : 1 ≤ K
  nonneg : 0 ≤ ε
  pos (v i) : 0 < T v i
  large (v i) : 4*ε ≤ T v i
  drop (v) {i j} (h : i < j) : 4*T v j ≤ T v i
  spread {v w} (h : v ≠ w) (i) : 2*K*T v i < T w i ∨ 2*K*T w i < T v i

/-- Nodes and their indices and (remaining) dimensions. No parent relation
is needed. -/
structure Forest (I Node : Type*) where
  r : ℕ
  idx : Node → I
  dim : Node → ℕ

namespace Forest

variable {V I Node : Type*}

/-- Abstract tropical depth test at a single site with coordinate values
`x`. `ready n i` asserts node `n` is ready to evaluate even through the
precision needed at `i`; if also ready at its own index, this node may be
used in the induction step. -/
structure Test [LT I] (F : Forest I Node) (T : V → I → ℝ) (ε K : ℝ)
    (x : V → I → ℝ) (ready : Node → I → Prop) : Prop where
  hier : Hierarchy T ε K
  values (v i) : 0 ≤ x v i
  unit (v) : ∃ i, x v i = 0
  start : ∃ n, F.dim n ≤ F.r ∧ ∀ i, ready n i
  skip {n i} : ready n i → i < F.idx n → ∀ v, T v i < x v i
  compare {n} : ready n (F.idx n) →
    ∀ {v}, x v (F.idx n) ≤ T v (F.idx n) → ∀ w, x w (F.idx n) ≤ K * x v (F.idx n)
  last {n} : ready n (F.idx n) → F.dim n = 0 → ∀ v, x v (F.idx n) = 0
  child {n} : ready n (F.idx n) →
    ∀ {v}, T v (F.idx n) / 2 ≤ x v (F.idx n) →
      ∃ m, F.idx n < F.idx m ∧ F.dim m < F.dim n ∧ ∀ i, F.idx n < i → ready m i

variable [Fintype I] [Fintype V]

/-- Near-minimal colors within each vertex separately. -/
def near (T x : V → I → ℝ) (ε : ℝ) : Finset (V × I) :=
  Finset.univ.filter fun (v, i) ↦
    ∀ j, x v i - T v i ≤ x v j - T v j + ε

variable {T x : V → I → ℝ} {ε : ℝ}

lemma mem_near (v : V) (i : I) :
    (v, i) ∈ near T x ε ↔ ∀ j, x v i - T v i ≤ x v j - T v j + ε := by
  simp [near]

lemma exists_near [Nonempty I] (h : 0 ≤ ε) (v : V) : ∃ i, (v, i) ∈ near T x ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ x v i - T v i)
    Finset.univ_nonempty
  exact ⟨i, (mem_near v i).mpr fun j ↦
    (hi j (Finset.mem_univ _)).trans (le_add_of_nonneg_right h)⟩

namespace Test

variable [LinearOrder I]
  {K : ℝ} {F : Forest I Node} {ready : Node → I → Prop} (h : F.Test T ε K x ready)
include h

lemma near_low {v i} (hv : (v, i) ∈ near T x ε) : x v i < T v i := by
  obtain ⟨z, hz⟩ := h.unit v
  have hi := (mem_near v i).mp hv z
  linarith only [hi, hz, h.hier.large v z, h.hier.pos v z]

lemma idx_le_of_near {v i n} (hv : (v, i) ∈ near T x ε)
    (hn : ready n i) : F.idx n ≤ i :=
  le_of_not_gt fun gt ↦ (h.near_low hv).not_ge (h.skip hn gt v).le

lemma before_high {v j i} (hv : (v, j) ∈ near T x ε) (hi : i < j) :
    T v i / 2 ≤ x v i := by
  linarith only [(mem_near v j).mp hv i, h.values v j, h.hier.drop v hi, h.hier.large v i]

private lemma trailAux {v j} (hv : (v, j) ∈ near T x ε)
    (d : ℕ) (n) (hd : F.dim n ≤ d)
    (hn : ready n (F.idx n)) (hj : ready n j) :
    ∃ (s : Finset I) (z : Node),
      F.idx z = j ∧ ready z j ∧ s.card + F.dim z ≤ d ∧
      (∀ i ∈ s, i < j) ∧
      ∀ i, ready n i → i ≤ j →
        ∃ m, i ≤ F.idx m ∧ F.idx m ∈ insert j s ∧ ready m i ∧ ready m (F.idx m) := by
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    rcases (h.idx_le_of_near hv hj).eq_or_lt with e|l
    · refine ⟨∅, n, e, hj, by simpa, by simp, fun i hr hi ↦ ?_⟩
      exact ⟨n, e.symm ▸ hi, by simp [e], hr, hn⟩

    obtain ⟨m, hidx, hmd, next⟩ := h.child hn (h.before_high hv l)
    obtain ⟨s, z, ez, rj, size, lt, covers⟩ :=
      ih (F.dim m) (hmd.trans_le hd) m le_rfl (next _ hidx) (next _ l)
    refine ⟨insert (F.idx n) s, z, ez, rj, ?_, ?_, fun i hr hi ↦ ?_⟩
    · have := Finset.card_insert_le (F.idx n) s
      omega
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact l
      exact lt i hi
    · rcases le_or_gt i (F.idx n) with li|gi
      · exact ⟨n, li, by simp, hr, hn⟩
      obtain ⟨b, ib, mem, r, rr⟩ := covers i (next _ gi) hi
      exact ⟨b, ib, Finset.insert_subset_insert _ (Finset.subset_insert ..) mem, r, rr⟩

private lemma impossible {n} (hr : ready n (F.idx n))
    {v w} (hv : (v, F.idx n) ∈ near T x ε) (hw : T w (F.idx n) / 2 ≤ x w (F.idx n))
    (lt : 2*K*T v (F.idx n) < T w (F.idx n)) : False := by
  have hv' := (h.near_low hv).le
  have hK := zero_le_one.trans h.hier.K_one
  have le := (h.compare hr hv' w).trans (mul_le_mul_of_nonneg_left hv' hK)
  linarith only [hw, le, lt]

private lemma trailCount {s : Finset I} {j : I}
    (upper : ∀ p ∈ near T x ε, p.2 ≤ j)
    (covers : ∀ i ≤ j, ∃ m, i ≤ F.idx m ∧ F.idx m ∈ insert j s ∧
      ready m i ∧ ready m (F.idx m)) :
    (near T x ε).card ≤ s.card + Fintype.card V ∧
    ((near T x ε).card = s.card + Fintype.card V →
      ∀ i ∈ s, ∃ v, (v, i) ∈ near T x ε) := by
  classical
  let bigger (p : V × I) := ∃ l, p.2 < l ∧ (p.1, l) ∈ near T x ε
  let A := (near T x ε).filter bigger
  let B := (near T x ε).filter (fun p ↦ ¬ bigger p)
  have total : A.card + B.card = (near T x ε).card :=
    Finset.card_filter_add_card_filter_not bigger
  have b : B.card ≤ Fintype.card V := by
    apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _)

    rintro ⟨v, i⟩ hi ⟨w, k⟩ hk e
    cases e
    obtain ⟨hvi, ni⟩ := Finset.mem_filter.mp hi
    obtain ⟨hvk, nk⟩ := Finset.mem_filter.mp hk
    rcases lt_trichotomy i k with l|rfl|l
    · exact (ni ⟨k, l, hvk⟩).elim
    · rfl
    · exact (nk ⟨i, l, hvi⟩).elim
  have eq : (A.image Prod.snd).card = A.card := by
    apply Finset.card_image_iff.mpr
    rintro ⟨v, i⟩ hi ⟨w, k⟩ hk e
    cases e
    obtain ⟨hvi, l, il, hvl⟩ := Finset.mem_filter.mp hi
    obtain ⟨hwi, t, it, hwt⟩ := Finset.mem_filter.mp hk
    obtain ⟨m, im, _, rm, _⟩ := covers i (upper _ hvi)
    cases le_antisymm (h.idx_le_of_near hvi rm) im
    by_cases e : v = w
    · rw [e]
    rcases h.hier.spread e (F.idx m) with lt|lt
    · exact (h.impossible rm hvi (h.before_high hwt it) lt).elim
    · exact (h.impossible rm hwi (h.before_high hvl il) lt).elim

  have sub : A.image Prod.snd ⊆ s := by
    intro i hi
    obtain ⟨⟨v, k⟩, hk, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hvk, l, kl, hvl⟩ := Finset.mem_filter.mp hk
    obtain ⟨m, km, mem, rm, _⟩ := covers k (upper _ hvk)
    cases le_antisymm (h.idx_le_of_near hvk rm) km
    exact (Finset.mem_insert.mp mem).resolve_left (ne_of_lt (lt_of_lt_of_le kl (upper _ hvl)))
  have le := Finset.card_le_card sub
  refine ⟨by omega, fun e i hi ↦ ?_⟩
  rw [← Finset.eq_of_subset_of_card_le sub (by omega)] at hi
  obtain ⟨⟨v, k⟩, hk, rfl⟩ := Finset.mem_image.mp hi
  exact ⟨v, (Finset.mem_filter.mp hk).1⟩

variable [Nonempty V] [Nonempty I]

private lemma complete :
    (near T x ε).card ≤ F.r + Fintype.card V ∧
    ((near T x ε).card = F.r + Fintype.card V →
      ∃ z, F.dim z = 0 ∧ ready z (F.idx z) ∧
        (∀ p ∈ near T x ε, p.2 ≤ F.idx z) ∧
        ∀ i ≤ F.idx z, ∃ m, i ≤ F.idx m ∧ F.idx m ≤ F.idx z ∧
          ready m i ∧ ready m (F.idx m) ∧ ∃ v, (v, F.idx m) ∈ near T x ε) := by
  have nonempty : (near T x ε).Nonempty := by
    obtain ⟨i, hi⟩ := exists_near (T := T) (x := x) h.hier.nonneg (Classical.ofNonempty : V)
    exact ⟨_, hi⟩
  obtain ⟨⟨v, j⟩, hv, upper⟩ := Finset.exists_max_image _ Prod.snd nonempty
  obtain ⟨n, hd, start⟩ := h.start
  obtain ⟨s, z, ez, rz, size, lt, covers⟩ := h.trailAux hv _ n hd (start _) (start _)
  cases ez
  obtain ⟨le, hits⟩ := h.trailCount upper (fun i ↦ covers i (start i))
  refine ⟨by omega, fun e ↦ ⟨z, by omega, rz, upper, fun i hi ↦ ?_⟩⟩
  obtain ⟨m, im, mem, rm, r⟩ := covers i (start i) hi

  rcases Finset.mem_insert.mp mem with e'|mem
  · exact ⟨m, im, e'.le, rm, r, v, by rw [e']; exact hv⟩
  exact ⟨m, im, (lt _ mem).le, rm, r, hits (by omega) _ mem⟩

/-- Count the total near-minimal colors over all vertices. -/
theorem card_near : (near T x ε).card ≤ F.r + Fintype.card V :=
  h.complete.1

/-- If the maximum possible number of near-minimal colors occurs,
then we reach a node `z` of dimension zero at the last index of any
such color. At any earlier index we have a node of that or later index,
ready at both indices, whose own index occurs in some vertex.
Use `idx_le_of_near` to recognize when this node has to have the same index.
Use `near_low` and `compare` to bound values in *all* vertices at the node's index. -/
theorem maximal (e : (near T x ε).card = F.r + Fintype.card V) :
    ∃ z, F.dim z = 0 ∧ ready z (F.idx z) ∧
      (∀ p ∈ near T x ε, p.2 ≤ F.idx z) ∧
      ∀ i ≤ F.idx z, ∃ m, i ≤ F.idx m ∧ F.idx m ≤ F.idx z ∧
        ready m i ∧ ready m (F.idx m) ∧ ∃ v, (v, F.idx m) ∈ near T x ε :=
  h.complete.2 e

end Test
end Forest

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
