module

public import Mathlib.Topology.Semicontinuity.Basic
import OAI.Optimization.Langlands.Lex
import Mathlib.Data.Prod.Lex

/-!
# Successive Pareto minimization

Coordinates carry natural-number priorities (smaller = more important).
At each priority we want Pareto-minimality among the ties at lower priorities.
A consequence of lexicographic minimization.
-/

@[expose] public section
noncomputable section

namespace OAI.Optimization.Langlands

variable {ι R : Type*}

/-- `x` is Pareto-minimal against `s` at each priority in turn.
We do not require membership in `s`. -/
def PriorityMin [LE R] (p : ι → ℕ) (s : Set (ι → R)) (x : ι → R) : Prop :=
  ∀ y ∈ s, ∀ n, (∀ i, p i < n → y i = x i) → (∀ i, p i = n → y i ≤ x i) →
    ∀ i, p i = n → y i = x i

theorem PriorityMin.induct [LE R] {p : ι → ℕ} {s : Set (ι → R)} {x : ι → R}
    (h : PriorityMin p s x) {y : ι → R} (hy : y ∈ s) (P : ι → Prop)
    (step : ∀ i, (∀ j, p j < p i → y j = x j ∧ P j) →
      y i ≤ x i ∧ (y i = x i → P i)) (i : ι) :
    y i = x i ∧ P i := by
  suffices ∀ n, ∀ j, p j = n → y j = x j ∧ P j from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ih' j (hj : p j < n) := ih _ hj j rfl
    have st j (hj : p j = n) := step j (hj.symm ▸ ih')
    intro j hj
    have eq := h y hy n (fun j hj => (ih' j hj).1) (fun j hj => (st j hj).1) j hj
    exact ⟨eq, (st j hj).2 eq⟩

variable [LinearOrder R] [TopologicalSpace R] [OrderTopology R]

theorem exists_priorityMin (p : ι → ℕ) {s : Set (ι → R)}
    (ks : IsCompact s) (hs : s.Nonempty) :
    ∃ x ∈ s, PriorityMin p s x := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let : WellFoundedLT ι := IsWellOrder.wf (r := @WellOrderingRel ι)
  obtain ⟨z, hz⟩ := hs
  let f : ℕ ×ₗ ι → (ι → R) → R := fun j =>
    let n := (ofLex j).1
    let i := (ofLex j).2
    if p i = n then fun x => x i else fun _ => z i
  have hf (j) : Continuous (f j) := by
    simp only [f]
    split
    · exact continuous_apply _
    · exact continuous_const
  obtain ⟨x, hx, hm⟩ := exists_lex_min ks ⟨z, hz⟩ f
    (fun j => (hf j).lowerSemicontinuous.lowerSemicontinuousOn _)
  refine ⟨x, hx, ?_⟩
  intro y hy n prev le i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    refine le_antisymm (le i hi) ?_
    have key (j : ℕ ×ₗ ι) (hj : j < toLex (n, i)) : f j x = f j y := by
      simp only [f]
      split
      · rename_i h
        rcases Prod.Lex.lt_iff.mp hj with h' | ⟨h₁, h₂⟩
        · exact (prev _ (h.trans_lt h')).symm
        · exact (ih _ h₂ (h.trans h₁)).symm
      · rfl
    simpa [f, hi] using hm y hy (toLex (n, i)) key

open Filter Topology

/-- A Pareto minimum in the closure of a range, with witnesses converging
along a countably incomplete ultrafilter. Index for witnesses stays small,
even if the domain has larger universe. -/
theorem exists_priorityMin_ultra {ι R : Type} [LinearOrder R] [TopologicalSpace R]
    [OrderTopology R] [CompactSpace R] {X : Type*} [Nonempty X]
    (p : ι → ℕ) (f : X → ι → R) :
    ∃ (x : ι → R), PriorityMin p (Set.range f) x ∧
    ∃ (I : Type) (l : Ultrafilter I), (∃ n : I → ℕ, Tendsto n l atTop) ∧
    ∃ y : I → X, ∀ j, Tendsto (fun i => f (y i) j) l (𝓝 (x j)) := by
  obtain ⟨x, hx, hm⟩ := exists_priorityMin p isClosed_closure.isCompact
    (Set.range_nonempty f).closure
  refine ⟨x, fun z hz => hm z (subset_closure hz), ?_⟩
  let l₀ : Filter (Set.range f) := comap Subtype.val (𝓝 x)
  let : l₀.NeBot := mem_closure_iff_comap_neBot.mp hx
  let l₁ := l₀ ×ˢ (atTop : Filter ℕ)
  refine ⟨_, Ultrafilter.of l₁, ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩, ?_⟩
  choose g hg using fun z : Set.range f => z.property
  refine ⟨fun i => g i.1, ?_⟩
  have h₀ : Tendsto Subtype.val l₀ (𝓝 x) := tendsto_comap
  have h₁ : Tendsto (fun i => f (g i.1)) l₁ (𝓝 x) := by
    simp_rw [hg]
    exact h₀.comp tendsto_fst
  exact tendsto_pi_nhds.mp (h₁.mono_left (Ultrafilter.of_le _))

end OAI.Optimization.Langlands
